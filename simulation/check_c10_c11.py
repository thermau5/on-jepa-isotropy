"""Monte Carlo check of the finite-sample expansions in Appendices C.10 and C.11.

Representation: E = ([M + sqrt(v) G]_d - M) Q^{-1/2}, M = T Q^{1/2}, v = sigma^2/n,
with n Q ~ Wishart_p(n) and G standard Gaussian.  Antithetic pairs +G, -G cancel
odd powers of sqrt(v), and v * |P_M(G) Q^{-1/2}|^2 (mean A_n) is a control variate.
"""
import sys
from concurrent.futures import ProcessPoolExecutor
import numpy as np

BATCH = 50000


def trunc(X, d):
    U, s, Vt = np.linalg.svd(X, full_matrices=False)
    return (U[..., :d] * s[..., None, :d]) @ Vt[..., :d, :]


def sym_pow(Q, a):
    w, V = np.linalg.eigh(Q)
    return (V * w[:, None, :] ** a) @ np.swapaxes(V, 1, 2)


def fro2(X):
    return np.einsum('...ij,...ij->...', X, X)


def wishart(rng, n, p, size):
    A = np.zeros((size, p, p))
    for i in range(p):
        A[:, i, i] = np.sqrt(rng.chisquare(n - i, size))
        for j in range(i):
            A[:, i, j] = rng.standard_normal(size)
    return A @ np.swapaxes(A, 1, 2)


def make_T(lam, m, p):
    T = np.zeros((m, p))
    T[np.arange(len(lam)), np.arange(len(lam))] = np.sqrt(lam)
    return T


def balance(B, c, v):
    U, s, Vt = np.linalg.svd(B, full_matrices=False)
    r = (s ** 2).sum(-1, keepdims=True)
    a = s / np.sqrt(1 + (2 * c * v / (r + v)) * s ** 2 / r)
    a *= np.sqrt(r / (a ** 2).sum(-1, keepdims=True))
    return (U * a[..., None, :]) @ Vt


def batch(args):
    seed, d, K, p, n, sigma, lam, c = args
    rng = np.random.default_rng(seed)
    m, v = K * d, sigma ** 2 / n
    T = make_T(lam, m, p)
    Q = wishart(rng, n, p, BATCH) / n
    Qh, Qi = sym_pow(Q, .5), sym_pow(Q, -.5)
    M = T @ Qh
    G = rng.standard_normal((BATCH, m, p))
    Pv = Qh[:, :, :d] @ np.linalg.solve(Q[:, :d, :d], Qh[:, :d, :])
    PG = G @ Pv
    PG[:, :d, :] = G[:, :d, :]
    lin = v * fro2(PG @ Qi)
    loss, diff = 0, 0
    for s in (1, -1):
        B = trunc(M + s * np.sqrt(v) * G, d) @ Qi
        e = fro2(B - T)
        loss = loss + e / 2
        diff = diff + (fro2(balance(B, c, v) - T) - e) / 2
    out = np.stack([loss - lin, lin, diff])
    return out.sum(1), (out ** 2).sum(1)


def run(pool, seed, reps, d, K, p, n, sigma, lam, c):
    b = reps // BATCH
    jobs = [((seed, i), d, K, p, n, sigma, lam, c) for i in range(b)]
    S = SS = 0
    for a, q in pool.map(batch, jobs):
        S, SS = S + a, SS + q
    N = b * BATCH
    mean = S / N
    return mean, np.sqrt((SS / N - mean ** 2) / N)


def constants(d, K, p, n, sigma):
    m, a, b, nu = K * d, K * d - d, p - d, n - d
    An = sigma ** 2 * (d * p / (n - p - 1) + a * d / (n - d - 1))
    cn = a * b * n ** 2 * (n - 1) * (3 * nu - b - 5) / (
        nu * (nu - 1) * (nu - 3) * (n - p - 1))
    k = d * (m + p - d)
    Cd = d + 1 - 2 / d
    return An, cn, k, Cd


def direct(seed, reps, d, K, p, n, sigma, lam):
    """ERM from raw samples (Z, Y), without the representation."""
    rng = np.random.default_rng(seed)
    m, T, out = K * d, make_T(lam, K * d, p), []
    for _ in range(reps // 5000):
        Z = rng.standard_normal((5000, n, p))
        Y = Z @ T.T + sigma * rng.standard_normal((5000, n, m))
        Qi = sym_pow(np.swapaxes(Z, 1, 2) @ Z / n, -.5)
        B = trunc(np.swapaxes(Y, 1, 2) @ Z / n @ Qi, d) @ Qi
        out.append(fro2(B - T))
    x = np.concatenate(out)
    return x.mean(), x.std() / np.sqrt(len(x))


if __name__ == '__main__':
    reps = int(float(sys.argv[1])) if len(sys.argv) > 1 else 2_000_000
    cases = [
        (2, 2, 4, [.5, .5]), (2, 2, 4, [.7, .3]), (2, 2, 4, [.85, .15]),
        (3, 2, 5, [1/3, 1/3, 1/3]), (3, 2, 5, [.5, .3, .2]), (2, 3, 6, [.6, .4]),
    ]
    sigma = .5
    with ProcessPoolExecutor(16) as pool:
        print('d K p  lam                    n  | A_n pred/sim z | '
              'C.10 v^2 term: sim/v^2 +- se, c_n*sum(1/lam) | C.11: sim/v^2 +- se, pred')
        for i, (d, K, p, lam) in enumerate(cases):
            lam = np.array(lam)
            pi = lam / lam.sum()
            u2, u3 = (pi ** 2).sum(), (pi ** 3).sum()
            for n in (200, 800, 3200):
                An, cn, k, Cd = constants(d, K, p, n, sigma)
                c = (k - 2) ** 2 / Cd
                v = sigma ** 2 / n
                mean, se = run(pool, 100 * i + n, reps, d, K, p, n, sigma, lam, c)
                D = K * d + p + 1 - (k + 2) * u2
                bal = (c ** 2 * (u3 - u2 ** 2) - 2 * c * D) / lam.sum()
                print(f'{d} {K} {p}  {np.round(lam,3)!s:22} {n:5d} | '
                      f'z={(mean[1]-An)/se[1]:+.1f} | '
                      f'{mean[0]/v**2:9.3f} +- {se[0]/v**2:.3f}  {cn*(1/lam).sum():9.3f} | '
                      f'{mean[2]/v**2:9.2f} +- {se[2]/v**2:.2f}  {bal:9.2f}', flush=True)
    lam = np.array([.7, .3])
    d, K, p, n = 2, 2, 4, 100
    An, cn, _, _ = constants(d, K, p, n, sigma)
    x, s = direct(7, 400_000, d, K, p, n, sigma, lam)
    print(f'direct ERM, n=100: sim {x:.6f} +- {s:.6f}, '
          f'A_n + v^2 c_n sum {An + (sigma**2/n)**2*cn*(1/lam).sum():.6f}, A_n only {An:.6f}')
