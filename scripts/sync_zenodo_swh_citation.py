#!/usr/bin/env python3
"""Synchronize and continuously verify Zenodo Version DOI & Software Heritage SWHID
across README.md, CITATION.cff, lakefile.toml, and GitHub Release notes.

Supports:
  - Fast every-commit CI contract verification:
      python3 scripts/sync_zenodo_swh_citation.py --check-contract [--check-live-apis]
  - Post-release / manual archival synchronization:
      python3 scripts/sync_zenodo_swh_citation.py --tag v1.92.1 [--trigger-swh] [--dry-run]
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
from typing import Any

import yaml

CONCEPT_DOI_DEFAULT = "10.5281/zenodo.25278540"
REPO_URL_DEFAULT = "https://github.com/ai-personas/field-lean"
USER_AGENT = "Mozilla/5.0 (compatible; Google-Agent; +https://developers.google.com/crawling/docs/crawlers-fetchers/google-agent)"

START_MARKER = "<!-- archival-identifiers:start -->"
END_MARKER = "<!-- archival-identifiers:end -->"

README_DOI_PAT = re.compile(
    r"Zenodo DOI \[`(10\.5281/zenodo\.\d+)`\]\(https://doi\.org/(10\.5281/zenodo\.\d+)\)"
)
README_CONCEPT_PAT = re.compile(
    r"\(latest: \[`(10\.5281/zenodo\.\d+)`\]\(https://doi\.org/(10\.5281/zenodo\.\d+)\)\)"
)
README_SWH_PAT = re.compile(r"Software Heritage \[`(swh:1:snp:[0-9a-f]{40})`\]")


def atomic_write_text(path: pathlib.Path, content: str, encoding: str = "utf-8") -> None:
    fd, tmp_name = tempfile.mkstemp(prefix=f".{path.name}.", dir=str(path.parent))
    try:
        with os.fdopen(fd, "w", encoding=encoding) as fh:
            fh.write(content)
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp_name, path)
    finally:
        if os.path.exists(tmp_name):
            os.unlink(tmp_name)


def http_json(
    url: str,
    *,
    method: str = "GET",
    payload: dict[str, Any] | None = None,
    headers: dict[str, str] | None = None,
    timeout: int = 25,
    max_retries: int = 3,
    backoff_base: float = 1.5,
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

    last_exc: Exception | None = None
    for attempt in range(1, max_retries + 1):
        try:
            req = urllib.request.Request(url, data=data, headers=req_headers, method=method)
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                raw = resp.read().decode("utf-8")
                return json.loads(raw) if raw.strip() else {}
        except urllib.error.HTTPError as exc:
            last_exc = exc
            if exc.code in {429, 500, 502, 503, 504} and attempt < max_retries:
                retry_after = exc.headers.get("Retry-After") if exc.headers else None
                wait_s = float(retry_after) if (retry_after and retry_after.isdigit()) else (backoff_base ** attempt)
                time.sleep(min(wait_s, 30.0))
                continue
            raise
        except (urllib.error.URLError, TimeoutError) as exc:
            last_exc = exc
            if attempt < max_retries:
                time.sleep(backoff_base ** attempt)
                continue
            raise
    assert last_exc is not None
    raise last_exc


def extract_lakefile_version(lakefile_path: pathlib.Path) -> str:
    raw = lakefile_path.read_text(encoding="utf-8")
    m = re.search(r'^version\s*=\s*"([^"]+)"', raw, flags=re.M)
    if not m:
        raise ValueError(f"Could not find top-level version in {lakefile_path}")
    return m.group(1).strip()


def validate_citation_cff_data(parsed: Any) -> dict[str, Any]:
    if not isinstance(parsed, dict):
        raise ValueError("CITATION.cff root must be a YAML mapping")
    required = ["cff-version", "title", "version", "doi", "date-released", "identifiers", "repository-code", "license"]
    missing = [k for k in required if not parsed.get(k)]
    if missing:
        raise ValueError(f"CITATION.cff missing required keys: {missing}")
    if str(parsed["cff-version"]) != "1.2.0":
        raise ValueError(f"Expected cff-version 1.2.0, got {parsed['cff-version']}")
    if not re.fullmatch(r"10\.5281/zenodo\.\d+", str(parsed["doi"])):
        raise ValueError(f"Invalid Zenodo DOI in CITATION.cff: {parsed['doi']}")
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", str(parsed["date-released"])):
        raise ValueError(f"Invalid date-released in CITATION.cff: {parsed['date-released']}")
    return parsed


def update_readme_text(orig: str, version_doi: str, concept_doi: str, swhid: str | None) -> str:
    if not README_DOI_PAT.search(orig):
        raise ValueError("Missing Zenodo DOI pattern in README.md")
    if not README_CONCEPT_PAT.search(orig):
        raise ValueError("Missing Zenodo Concept DOI pattern in README.md")
    if not README_SWH_PAT.search(orig):
        raise ValueError("Missing Software Heritage SWHID pattern in README.md")

    updated = README_DOI_PAT.sub(
        f"Zenodo DOI [`{version_doi}`](https://doi.org/{version_doi})", orig, count=1
    )
    updated = README_CONCEPT_PAT.sub(
        f"(latest: [`{concept_doi}`](https://doi.org/{concept_doi}))", updated, count=1
    )
    if swhid:
        updated = README_SWH_PAT.sub(f"Software Heritage [`{swhid}`]", updated, count=1)
    return updated


def update_citation_cff_text(
    orig: str,
    tag: str,
    version_doi: str,
    date_released: str,
    swhid: str | None,
) -> str:
    ver_no_v = tag.lstrip("v")
    updated = re.sub(r'^version:\s*"[^"]*"', f'version: "{ver_no_v}"', orig, count=1, flags=re.M)
    if date_released and re.fullmatch(r"\d{4}-\d{2}-\d{2}", date_released):
        updated = re.sub(r'^date-released:\s*"[^"]*"', f'date-released: "{date_released}"', updated, count=1, flags=re.M)
    updated = re.sub(r'^doi:\s*"[^"]*"', f'doi: "{version_doi}"', updated, count=1, flags=re.M)

    if f'value: "{version_doi}"' not in updated:
        doi_block = (
            f'  - type: doi\n'
            f'    value: "{version_doi}"\n'
            f'    description: "Zenodo archival DOI for FieldLean {tag}"\n'
        )
        updated, n = re.subn(r"^(identifiers:\n)", r"\1" + doi_block, updated, count=1, flags=re.M)
        if n != 1:
            raise ValueError("Could not find 'identifiers:' section in CITATION.cff")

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

    parsed = validate_citation_cff_data(yaml.safe_load(updated))
    if parsed.get("doi") != version_doi or str(parsed.get("version")) != ver_no_v:
        raise ValueError("CITATION.cff validation failed after update")
    return updated


def check_contract(
    repo_root: pathlib.Path,
    *,
    concept_doi: str,
    repo_url: str,
    live_apis: bool = False,
) -> int:
    cff_path = repo_root / "CITATION.cff"
    readme_path = repo_root / "README.md"
    lakefile_path = repo_root / "lakefile.toml"

    cff_raw = cff_path.read_text(encoding="utf-8")
    parsed = validate_citation_cff_data(yaml.safe_load(cff_raw))
    cff_ver = str(parsed["version"]).strip()
    cff_doi = str(parsed["doi"]).strip()
    print(f"[CONTRACT:CITATION.cff] OK (cff-version={parsed['cff-version']}, version={cff_ver}, doi={cff_doi})")

    lake_ver = extract_lakefile_version(lakefile_path)
    if cff_ver != lake_ver:
        raise ValueError(f"Version drift: CITATION.cff ({cff_ver}) != lakefile.toml ({lake_ver})")
    print(f"[CONTRACT:VERSION] OK (CITATION.cff == lakefile.toml == {lake_ver})")

    readme_raw = readme_path.read_text(encoding="utf-8")
    m_doi = README_DOI_PAT.search(readme_raw)
    m_con = README_CONCEPT_PAT.search(readme_raw)
    m_swh = README_SWH_PAT.search(readme_raw)
    if not m_doi or m_doi.group(1) != m_doi.group(2) or m_doi.group(1) != cff_doi:
        raise ValueError(f"README.md Zenodo DOI mismatch vs CITATION.cff ({cff_doi})")
    if not m_con or m_con.group(1) != m_con.group(2) or m_con.group(1) != concept_doi:
        raise ValueError(f"README.md Concept DOI mismatch vs {concept_doi}")
    if not m_swh:
        raise ValueError("README.md missing valid Software Heritage SWHID anchor")
    swhid = m_swh.group(1)
    print(f"[CONTRACT:README.md] OK (doi={cff_doi}, concept={concept_doi}, swh={swhid})")

    # In-memory dry-run mutation round-trip test
    test_doi = "10.5281/zenodo.99999999"
    test_swh = "swh:1:snp:" + ("a" * 40)
    r_mut = update_readme_text(readme_raw, test_doi, concept_doi, test_swh)
    c_mut = update_citation_cff_text(cff_raw, "v9.99.9", test_doi, "2026-12-22", test_swh)
    assert test_doi in r_mut and test_swh in r_mut and test_doi in c_mut
    print("[CONTRACT:DRY-RUN] OK (in-memory update_readme & update_citation_cff round-trip passed)")

    if live_apis:
        dc = http_json(f"https://api.datacite.org/dois/{concept_doi}")
        assert isinstance(dc, dict) and "data" in dc
        attrs = dc["data"]["attributes"]
        has_vers = [r for r in attrs.get("relatedIdentifiers", []) if r.get("relationType") == "HasVersion"]
        print(f"[LIVE:DataCite] OK {concept_doi} (version={attrs.get('version')}, HasVersion={len(has_vers)})")

        encoded = urllib.parse.quote(repo_url.rstrip("/"), safe="")
        visits = http_json(f"https://archive.softwareheritage.org/api/1/origin/{encoded}/visits/")
        assert isinstance(visits, list) and len(visits) > 0
        print(f"[LIVE:SWH] OK ({len(visits)} visits archived)")

    print("[CONTRACT:PASS] All Zenodo DOI & Software Heritage archival contract checks passed.")
    return 0


def poll_datacite_version_doi(
    concept_doi: str,
    tag: str,
    *,
    timeout_seconds: int = 600,
    interval_seconds: int = 20,
) -> tuple[str, str]:
    acceptable_versions = {tag, tag.lstrip("v"), f"v{tag.lstrip('v')}"}
    checked_versions: dict[str, tuple[str, str]] = {}
    deadline = time.monotonic() + timeout_seconds
    attempt = 0
    while True:
        attempt += 1
        try:
            dc = http_json(f"https://api.datacite.org/dois/{concept_doi}")
            assert isinstance(dc, dict)
            attrs = dc["data"]["attributes"]
            has_versions = [
                r["relatedIdentifier"]
                for r in attrs.get("relatedIdentifiers", [])
                if r.get("relationType") == "HasVersion" and r.get("relatedIdentifier")
            ]
            has_versions_sorted = sorted(
                set(has_versions),
                key=lambda d: int(re.search(r"(\d+)$", d).group(1)) if re.search(r"(\d+)$", d) else 0,
                reverse=True,
            )
            for vid in has_versions_sorted:
                if vid not in checked_versions:
                    try:
                        vdc = http_json(f"https://api.datacite.org/dois/{vid}")
                        assert isinstance(vdc, dict)
                        va = vdc["data"]["attributes"]
                        ver = str(va.get("version") or "").strip()
                        created = str(va.get("created") or "").strip()[:10]
                        if ver:
                            checked_versions[vid] = (ver, created)
                    except Exception:
                        continue
                if vid in checked_versions:
                    ver, created = checked_versions[vid]
                    if ver in acceptable_versions:
                        return vid, created
        except Exception as exc:
            print(f"[DataCite] Attempt {attempt} error: {exc}", flush=True)
        if time.monotonic() >= deadline:
            raise TimeoutError(f"Timed out waiting for Zenodo/DataCite version DOI for {tag}")
        time.sleep(interval_seconds)


def resolve_swh_snapshot(
    repo_url: str,
    *,
    trigger_save: bool = True,
    timeout_seconds: int = 300,
    interval_seconds: int = 15,
) -> str | None:
    clean_url = repo_url.rstrip("/")
    save_id: int | None = None
    if trigger_save:
        try:
            save_resp = http_json(
                f"https://archive.softwareheritage.org/api/1/origin/save/git/url/{clean_url}/",
                method="POST",
            )
            if isinstance(save_resp, dict):
                save_id = save_resp.get("id")
        except Exception as exc:
            print(f"[SWH] Save Code Now POST warning ({exc}); falling back to latest visit.", flush=True)

    if save_id is not None:
        deadline = time.monotonic() + timeout_seconds
        while time.monotonic() < deadline:
            try:
                status = http_json(f"https://archive.softwareheritage.org/api/1/origin/save/{save_id}/")
                if isinstance(status, dict):
                    swhid = status.get("snapshot_swhid")
                    if swhid and re.fullmatch(r"swh:1:snp:[0-9a-f]{40}", swhid):
                        return swhid
                    if status.get("save_task_status") in {"failed", "not created"}:
                        break
            except Exception:
                pass
            time.sleep(interval_seconds)

    try:
        encoded = urllib.parse.quote(clean_url, safe="")
        visits = http_json(f"https://archive.softwareheritage.org/api/1/origin/{encoded}/visits/")
        if isinstance(visits, list):
            for v in visits:
                if v.get("status") == "full" and v.get("snapshot"):
                    return f"swh:1:snp:{v['snapshot']}"
    except Exception:
        pass
    return None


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
    rel = http_json(f"https://api.github.com/repos/{repo_slug}/releases/tags/{urllib.parse.quote(tag)}", headers=headers)
    assert isinstance(rel, dict)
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
    marker_pat = re.compile(re.escape(START_MARKER) + r".*?" + re.escape(END_MARKER), flags=re.S)
    new_body = marker_pat.sub(section, body, count=1) if marker_pat.search(body) else (body.rstrip() + ("\n\n" if body.strip() else "") + section + "\n")
    if new_body == body:
        return False
    http_json(f"https://api.github.com/repos/{repo_slug}/releases/{rel_id}", method="PATCH", payload={"body": new_body}, headers=headers)
    return True


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify or sync Zenodo DOI & Software Heritage SWHID.")
    parser.add_argument("--tag", help="GitHub Release tag (e.g. v1.92.1)")
    parser.add_argument("--check-contract", action="store_true", help="Fast CI contract verification across CITATION.cff, lakefile.toml, and README.md")
    parser.add_argument("--check-live-apis", action="store_true", help="With --check-contract, perform read-only DataCite & SWH probes")
    parser.add_argument("--concept-doi", default=CONCEPT_DOI_DEFAULT)
    parser.add_argument("--repo-url", default=REPO_URL_DEFAULT)
    parser.add_argument("--repo-slug", default="ai-personas/field-lean")
    parser.add_argument("--timeout", type=int, default=600)
    parser.add_argument("--interval", type=int, default=20)
    parser.add_argument("--trigger-swh", action="store_true")
    parser.add_argument("--no-release-update", action="store_true")
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args()

    repo_root = pathlib.Path(__file__).resolve().parent.parent
    if args.check_contract:
        return check_contract(repo_root, concept_doi=args.concept_doi, repo_url=args.repo_url, live_apis=args.check_live_apis)

    if not args.tag:
        parser.error("--tag is required unless --check-contract is passed")

    swhid = resolve_swh_snapshot(args.repo_url, trigger_save=args.trigger_swh)
    version_doi, date_released = poll_datacite_version_doi(args.concept_doi, args.tag, timeout_seconds=args.timeout, interval_seconds=args.interval)

    gh_output = os.environ.get("GITHUB_OUTPUT")
    if gh_output:
        with open(gh_output, "a", encoding="utf-8") as fh:
            fh.write(f"zenodo_doi={version_doi}\ndate_released={date_released}\nswhid={swhid or ''}\n")

    if args.dry_run:
        print(f"[DRY-RUN] tag={args.tag} zenodo_doi={version_doi} date={date_released} swhid={swhid}")
        return 0

    readme_path = repo_root / "README.md"
    cff_path = repo_root / "CITATION.cff"
    new_readme = update_readme_text(readme_path.read_text(encoding="utf-8"), version_doi, args.concept_doi, swhid)
    new_cff = update_citation_cff_text(cff_path.read_text(encoding="utf-8"), args.tag, version_doi, date_released, swhid)
    atomic_write_text(readme_path, new_readme)
    atomic_write_text(cff_path, new_cff)

    token = os.environ.get("GITHUB_TOKEN", "").strip()
    if not args.no_release_update and token:
        update_github_release_notes(args.repo_slug, args.tag, version_doi, args.concept_doi, swhid, args.repo_url, token)
    return 0


if __name__ == "__main__":
    sys.exit(main())
