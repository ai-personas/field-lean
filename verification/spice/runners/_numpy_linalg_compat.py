"""Pure-NumPy fallback for the 7 `scipy.linalg` primitives (`solve`, `det`, `inv`, `norm`,
`eigvals`, `eigvalsh`, `expm`) when `scipy` is not installed in a minimal Python environment."""

from __future__ import annotations

import math
import numpy as np

det = np.linalg.det
inv = np.linalg.inv
norm = np.linalg.norm
eigvals = np.linalg.eigvals


def solve(a: np.ndarray, b: np.ndarray, **kwargs) -> np.ndarray:
    return np.linalg.solve(a, b)


def eigvalsh(a: np.ndarray, b: np.ndarray | None = None) -> np.ndarray:
    if b is None:
        return np.linalg.eigvalsh(a)
    chol = np.linalg.cholesky(b)
    chol_inv = np.linalg.inv(chol)
    reduced = chol_inv @ a @ chol_inv.conj().T
    reduced = 0.5 * (reduced + reduced.conj().T)
    return np.linalg.eigvalsh(reduced)


def expm(a: np.ndarray) -> np.ndarray:
    """Higham [6/6] Padé scaling-and-squaring matrix exponential in pure NumPy."""
    arr = np.asarray(a, dtype=np.complex128 if np.iscomplexobj(a) else np.float64)
    n = arr.shape[0]
    eye = np.eye(n, dtype=arr.dtype)
    nrm = float(np.linalg.norm(arr, ord=1))
    s = max(0, int(math.ceil(math.log2(max(nrm / 0.5, 1.0)))))
    m = arr / (2.0 ** s)
    c = (
        1.0,
        1.0 / 2.0,
        5.0 / 44.0,
        1.0 / 66.0,
        1.0 / 792.0,
        1.0 / 15840.0,
        1.0 / 665280.0,
    )
    m2 = m @ m
    m4 = m2 @ m2
    m6 = m4 @ m2
    u = m @ (c[1] * eye + c[3] * m2 + c[5] * m4)
    v = c[0] * eye + c[2] * m2 + c[4] * m4 + c[6] * m6
    res = np.linalg.solve(v - u, v + u)
    for _ in range(s):
        res = res @ res
    return res
