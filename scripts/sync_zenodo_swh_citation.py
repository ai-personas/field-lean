#!/usr/bin/env python3
"""Synchronize minted Zenodo Version DOI & Software Heritage SWHID into README.md,
CITATION.cff, and the GitHub Release notes after a GitHub Release is published.

Uses only open public APIs (DataCite REST API + Software Heritage API) and the
built-in GITHUB_TOKEN (for updating GitHub Release notes). Zero Zenodo secrets required.
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from typing import Any

import yaml

CONCEPT_DOI_DEFAULT = "10.5281/zenodo.25278540"
REPO_URL_DEFAULT = "https://github.com/ai-personas/field-lean"
USER_AGENT = "field-lean-citation-sync/1.0 (+https://github.com/ai-personas/field-lean)"

START_MARKER = "<!-- archival-identifiers:start -->"
END_MARKER = "<!-- archival-identifiers:end -->"


def http_json(
    url: str,
    *,
    method: str = "GET",
    payload: dict[str, Any] | None = None,
    headers: dict[str, str] | None = None,
    timeout: int = 25,
) -> dict[str, Any] | list[Any]:
    req_headers = {
        "Accept": "application/json",
        "User-Agent": USER_AGENT,
    }
    if headers:
        req_headers.update(headers)
    data = None
    if payload is not None:
        data = json.dumps(payload).encode("utf-8")
        req_headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=req_headers, method=method)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read().decode("utf-8")
        return json.loads(raw) if raw.strip() else {}


def poll_datacite_version_doi(
    concept_doi: str,
    tag: str,
    *,
    timeout_seconds: int = 600,
    interval_seconds: int = 20,
) -> tuple[str, str]:
    """Poll DataCite REST API until Zenodo publishes the version DOI matching `tag`."""
    acceptable_versions = {tag, tag.lstrip("v"), f"v{tag.lstrip('v')}"}
    checked_versions: dict[str, tuple[str, str]] = {}
    deadline = time.monotonic() + timeout_seconds
    attempt = 0

    while True:
        attempt += 1
        try:
            dc = http_json(f"https://api.datacite.org/dois/{concept_doi}")
            attrs = dc["data"]["attributes"]
            has_versions = [
                r["relatedIdentifier"]
                for r in attrs.get("relatedIdentifiers", [])
                if r.get("relationType") == "HasVersion" and r.get("relatedIdentifier")
            ]
            # Check newest-looking IDs first (Zenodo numeric suffix increases monotonically)
            has_versions_sorted = sorted(
                set(has_versions),
                key=lambda d: int(re.search(r"(\d+)$", d).group(1)) if re.search(r"(\d+)$", d) else 0,
                reverse=True,
            )
            for vid in has_versions_sorted:
                if vid not in checked_versions:
                    try:
                        vdc = http_json(f"https://api.datacite.org/dois/{vid}")
                        va = vdc["data"]["attributes"]
                        ver = str(va.get("version") or "").strip()
                        created = str(va.get("created") or "").strip()[:10]
                        if ver:
                            checked_versions[vid] = (ver, created)
                    except Exception as exc:
                        print(f"[DataCite] Transient lookup error for {vid}: {exc}", flush=True)
                        continue
                ver, created = checked_versions[vid]
                if ver in acceptable_versions:
                    print(
                        f"[DataCite] Matched {tag} -> {vid} (version={ver}, created={created}) on attempt {attempt}",
                        flush=True,
                    )
                    return vid, created
            print(
                f"[DataCite] Attempt {attempt}: {len(has_versions_sorted)} versions seen, waiting for {tag}...",
                flush=True,
            )
        except Exception as exc:
            print(f"[DataCite] Attempt {attempt} error: {exc}", flush=True)

        if time.monotonic() >= deadline:
            raise TimeoutError(
                f"Timed out after {timeout_seconds}s waiting for Zenodo/DataCite version DOI for {tag} "
                f"(concept DOI {concept_doi})."
            )
        time.sleep(interval_seconds)


def resolve_swh_snapshot(
    repo_url: str,
    *,
    trigger_save: bool = True,
    timeout_seconds: int = 300,
    interval_seconds: int = 15,
) -> str | None:
    """Trigger Software Heritage Save Code Now (optional) and poll for snapshot_swhid."""
    clean_url = repo_url.rstrip("/")
    save_id: int | None = None

    if trigger_save:
        try:
            save_resp = http_json(
                f"https://archive.softwareheritage.org/api/1/origin/save/git/url/{clean_url}/",
                method="POST",
            )
            save_id = save_resp.get("id")
            print(
                f"[SWH] Save Code Now submitted: id={save_id}, status={save_resp.get('save_request_status')}",
                flush=True,
            )
        except Exception as exc:
            print(f"[SWH] Warning: Save Code Now POST failed ({exc}); falling back to latest visit.", flush=True)

    if save_id is not None:
        deadline = time.monotonic() + timeout_seconds
        while True:
            try:
                status = http_json(f"https://archive.softwareheritage.org/api/1/origin/save/{save_id}/")
                task_status = status.get("save_task_status")
                swhid = status.get("snapshot_swhid")
                if swhid and re.fullmatch(r"swh:1:snp:[0-9a-f]{40}", swhid):
                    print(f"[SWH] Save #{save_id} succeeded -> {swhid}", flush=True)
                    return swhid
                if task_status in {"failed", "not created"}:
                    print(f"[SWH] Save #{save_id} ended with task_status={task_status}", flush=True)
                    break
                print(f"[SWH] Waiting on save #{save_id} (task_status={task_status})...", flush=True)
            except Exception as exc:
                print(f"[SWH] Poll error for save #{save_id}: {exc}", flush=True)

            if time.monotonic() >= deadline:
                print(f"[SWH] Timed out waiting on save #{save_id}; checking latest visit.", flush=True)
                break
            time.sleep(interval_seconds)

    # Fallback: latest full visit on Software Heritage
    try:
        encoded = urllib.parse.quote(clean_url, safe="")
        visits = http_json(f"https://archive.softwareheritage.org/api/1/origin/{encoded}/visits/")
        if isinstance(visits, list):
            for v in visits:
                if v.get("status") == "full" and v.get("snapshot"):
                    swhid = f"swh:1:snp:{v['snapshot']}"
                    print(f"[SWH] Resolved latest full visit -> {swhid} ({v.get('date')})", flush=True)
                    return swhid
    except Exception as exc:
        print(f"[SWH] Warning: fallback visits lookup failed ({exc})", flush=True)
    return None


def update_readme(
    readme_path: pathlib.Path,
    version_doi: str,
    concept_doi: str,
    swhid: str | None,
) -> bool:
    orig = readme_path.read_text(encoding="utf-8")
    updated = orig

    doi_pat = re.compile(
        r"Zenodo DOI \[`10\.5281/zenodo\.\d+`\]\(https://doi\.org/10\.5281/zenodo\.\d+\)"
    )
    doi_repl = f"Zenodo DOI [`{version_doi}`](https://doi.org/{version_doi})"
    if not doi_pat.search(updated):
        raise ValueError("Could not find 'Zenodo DOI [`10.5281/zenodo....`](...)' pattern in README.md")
    updated = doi_pat.sub(doi_repl, updated, count=1)

    concept_pat = re.compile(
        r"\(latest: \[`10\.5281/zenodo\.\d+`\]\(https://doi\.org/10\.5281/zenodo\.\d+\)\)"
    )
    if concept_pat.search(updated):
        updated = concept_pat.sub(
            f"(latest: [`{concept_doi}`](https://doi.org/{concept_doi}))", updated, count=1
        )

    if swhid:
        swh_pat = re.compile(r"Software Heritage \[`swh:1:snp:[0-9a-f]{40}`\]")
        if swh_pat.search(updated):
            updated = swh_pat.sub(f"Software Heritage [`{swhid}`]", updated, count=1)

    if updated != orig:
        readme_path.write_text(updated, encoding="utf-8")
        print(f"[README] Updated {readme_path}", flush=True)
        return True
    print(f"[README] Already up to date ({version_doi})", flush=True)
    return False


def update_citation_cff(
    cff_path: pathlib.Path,
    tag: str,
    version_doi: str,
    date_released: str,
    swhid: str | None,
) -> bool:
    orig = cff_path.read_text(encoding="utf-8")
    updated = orig
    ver_no_v = tag.lstrip("v")

    updated = re.sub(r'^version:\s*"[^"]*"', f'version: "{ver_no_v}"', updated, count=1, flags=re.M)
    if date_released and re.fullmatch(r"\d{4}-\d{2}-\d{2}", date_released):
        updated = re.sub(
            r'^date-released:\s*"[^"]*"',
            f'date-released: "{date_released}"',
            updated,
            count=1,
            flags=re.M,
        )
    updated = re.sub(r'^doi:\s*"[^"]*"', f'doi: "{version_doi}"', updated, count=1, flags=re.M)

    # Prepend new Zenodo DOI identifier if not already recorded
    if f'value: "{version_doi}"' not in updated:
        doi_block = (
            f'  - type: doi\n'
            f'    value: "{version_doi}"\n'
            f'    description: "Zenodo archival DOI for FieldLean {tag}"\n'
        )
        updated, n = re.subn(r"^(identifiers:\n)", r"\1" + doi_block, updated, count=1, flags=re.M)
        if n != 1:
            raise ValueError("Could not find 'identifiers:' section in CITATION.cff")

    # Prepend new SWH snapshot identifier before the first existing SWH entry if not already recorded
    if swhid and f'value: "{swhid}"' not in updated:
        swh_block = (
            f'  - type: swh\n'
            f'    value: "{swhid}"\n'
            f'    description: "Software Heritage permanent archival snapshot of {tag}"\n'
        )
        if re.search(r"^  - type: swh\n", updated, flags=re.M):
            updated = re.sub(r"^(  - type: swh\n)", swh_block + r"\1", updated, count=1, flags=re.M)
        else:
            updated = re.sub(r"^(repository-code:)", swh_block + r"\1", updated, count=1, flags=re.M)

    # Validate resulting YAML before writing
    parsed = yaml.safe_load(updated)
    if not isinstance(parsed, dict) or parsed.get("doi") != version_doi or str(parsed.get("version")) != ver_no_v:
        raise ValueError(
            f"CITATION.cff validation failed after update: version={parsed.get('version')}, doi={parsed.get('doi')}"
        )

    if updated != orig:
        cff_path.write_text(updated, encoding="utf-8")
        print(f"[CITATION.cff] Updated {cff_path} (v{ver_no_v}, {version_doi})", flush=True)
        return True
    print(f"[CITATION.cff] Already up to date (v{ver_no_v}, {version_doi})", flush=True)
    return False


def update_github_release_notes(
    repo_slug: str,
    tag: str,
    version_doi: str,
    concept_doi: str,
    swhid: str | None,
    repo_url: str,
    token: str,
) -> bool:
    headers = {
        "Authorization": f"Bearer {token}",
        "X-GitHub-Api-Version": "2022-11-28",
        "Accept": "application/vnd.github+json",
    }
    rel = http_json(
        f"https://api.github.com/repos/{repo_slug}/releases/tags/{urllib.parse.quote(tag)}",
        headers=headers,
    )
    rel_id = rel["id"]
    body = rel.get("body") or ""

    lines = [
        START_MARKER,
        "### Permanent Archival Identifiers",
        f"- **Zenodo CERN DOI (`{tag}`)**: [`{version_doi}`](https://doi.org/{version_doi}) "
        f"(Concept DOI: [`{concept_doi}`](https://doi.org/{concept_doi}))",
    ]
    if swhid:
        lines.append(
            f"- **Software Heritage Snapshot**: [`{swhid}`]"
            f"(https://archive.softwareheritage.org/browse/origin/directory/?origin_url={repo_url.rstrip('/')})"
        )
    lines.append(END_MARKER)
    section = "\n".join(lines)

    marker_pat = re.compile(
        re.escape(START_MARKER) + r".*?" + re.escape(END_MARKER),
        flags=re.S,
    )
    if marker_pat.search(body):
        new_body = marker_pat.sub(section, body, count=1)
    else:
        sep = "\n\n" if body.strip() else ""
        new_body = body.rstrip() + sep + section + "\n"

    if new_body == body:
        print(f"[Release] Release notes for {tag} already up to date.", flush=True)
        return False

    http_json(
        f"https://api.github.com/repos/{repo_slug}/releases/{rel_id}",
        method="PATCH",
        payload={"body": new_body},
        headers=headers,
    )
    print(f"[Release] Updated GitHub Release notes for {tag} (id={rel_id}).", flush=True)
    return True


def main() -> int:
    parser = argparse.ArgumentParser(description="Sync Zenodo DOI and SWHID into README.md, CITATION.cff, and Release.")
    parser.add_argument("--tag", required=True, help="GitHub Release tag (e.g., v1.92.1)")
    parser.add_argument("--concept-doi", default=CONCEPT_DOI_DEFAULT, help="Zenodo Concept DOI")
    parser.add_argument("--repo-url", default=REPO_URL_DEFAULT, help="Public GitHub repository URL")
    parser.add_argument("--repo-slug", default="ai-personas/field-lean", help="GitHub owner/repo slug")
    parser.add_argument("--timeout", type=int, default=600, help="DataCite polling timeout in seconds")
    parser.add_argument("--interval", type=int, default=20, help="DataCite polling interval in seconds")
    parser.add_argument("--trigger-swh", action="store_true", help="Submit a new SWH Save Code Now request")
    parser.add_argument("--no-release-update", action="store_true", help="Skip updating GitHub Release notes")
    parser.add_argument("--dry-run", action="store_true", help="Resolve IDs without editing files or GitHub Release")
    args = parser.parse_args()

    swhid = resolve_swh_snapshot(args.repo_url, trigger_save=args.trigger_swh)
    version_doi, date_released = poll_datacite_version_doi(
        args.concept_doi,
        args.tag,
        timeout_seconds=args.timeout,
        interval_seconds=args.interval,
    )

    # Export outputs for GitHub Actions if running in CI
    gh_output = os.environ.get("GITHUB_OUTPUT")
    if gh_output:
        with open(gh_output, "a", encoding="utf-8") as fh:
            fh.write(f"zenodo_doi={version_doi}\n")
            fh.write(f"date_released={date_released}\n")
            fh.write(f"swhid={swhid or ''}\n")

    if args.dry_run:
        print(f"[DRY-RUN] tag={args.tag} zenodo_doi={version_doi} date={date_released} swhid={swhid}", flush=True)
        return 0

    repo_root = pathlib.Path(__file__).resolve().parent.parent
    update_readme(repo_root / "README.md", version_doi, args.concept_doi, swhid)
    update_citation_cff(repo_root / "CITATION.cff", args.tag, version_doi, date_released, swhid)

    token = os.environ.get("GITHUB_TOKEN", "").strip()
    if not args.no_release_update and token:
        update_github_release_notes(
            args.repo_slug,
            args.tag,
            version_doi,
            args.concept_doi,
            swhid,
            args.repo_url,
            token,
        )
    elif not args.no_release_update:
        print("[Release] GITHUB_TOKEN not set; skipping GitHub Release notes update.", flush=True)

    return 0


if __name__ == "__main__":
    sys.exit(main())
