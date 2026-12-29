"""Figure 8. Compare rank-d ERMs across spectra using paired Gaussian samples."""

from pathlib import Path

import numpy as np
import pandas as pd
from threadpoolctl import threadpool_limits

from data.synthetic import orthonormal_matrix
from experiments.common import ROOT, load_config, parse_args
from experiments.moment_bounds import sym_power


def evaluate_fit(t, basis, sigma_min, gram, noise_cross, inv_sqrt, blocks):
    """Fit from the sample moments and evaluate population excess risk per block."""
    d = basis.shape[1]
    # Z has identity population covariance. The ERM uses sample whitening.
    operator = (t @ gram + noise_cross) @ inv_sqrt
    directions = np.linalg.eigh(operator.T @ operator)[1][:, -d:]
    estimate = (operator @ directions) @ (directions.T @ inv_sqrt)
    residual = directions - basis @ (basis.T @ directions)
    error = operator - t
    eta = np.sqrt(np.linalg.eigvalsh(error.T @ error)[-1])
    bound = min(1.0, eta / (sigma_min - eta)) if eta < sigma_min else 1.0
    return {
        "operator_error_op": eta,
        "theorem_subspace_error": np.linalg.norm(residual, ord=2),
        "empirical_subspace_bound_clipped": bound,
        "excess_risk": np.sum((estimate - t) ** 2) / blocks,
    }


def run(config_path: str | Path, output_path: str | Path) -> pd.DataFrame:
    config = load_config(config_path)
    base = config["base"]
    n, p, d, k = (base[key] for key in ("n_train", "context_dim", "d", "K"))
    sigma, tau = base["sigma_y"], base["spectrum_trace"]
    decays = config["sweep"]["spectrum_decay"]
    if base["r_star"] != p or base["sigma_z"] != 0 or base["target_dim"] != d:
        raise ValueError("Figure 8 requires r_star=context_dim, sigma_z=0 and target_dim=d")
    if not (n > p + 1 and p > d >= 2 and k >= 2 and sigma > 0 and tau > 0):
        raise ValueError("Invalid dimensions, noise or trace for the Gaussian risk comparison")
    if len(set(decays)) != len(decays) or 1.0 not in decays or not all(0 < r <= 1 for r in decays):
        raise ValueError("Specify distinct decays in (0, 1] including the flat spectrum at 1")

    # The first d latent coordinates carry signal. Fix both singular frames
    # across the sweep and group the Kd output coordinates into K blocks.
    design = np.random.default_rng(base["design_seed"])
    c = orthonormal_matrix(p, p, design)
    basis = c[:, :d]
    left = orthonormal_matrix(k * d, d, design)
    tasks = {}
    for decay in decays:
        weights = decay ** np.arange(d, dtype=float)
        eigenvalues = tau * weights / weights.sum()
        t = (left * np.sqrt(eigenvalues)) @ basis.T
        # Subtraction at the flat spectrum cancels the common term in (4.2).
        coefficient = 3 * d * (k - 1) * (p - d) * sigma**4 / (k * n**2)
        penalty = np.sum((eigenvalues - tau / d) ** 2 / eigenvalues) / (tau / d) ** 2
        tasks[decay] = t, {
            "spectrum_decay": decay,
            "oracle_trace_h": tau,
            "relative_gap_sq": eigenvalues[-1] / eigenvalues[0],
            "oracle_sigma_at_bottleneck_rank": np.sqrt(eigenvalues[-1]),
            "leading_risk_gap": coefficient * penalty,
        }

    rows = []
    with threadpool_limits(limits=1, user_api="blas"):
        for seed in range(base["n_draws"]):
            rng = np.random.default_rng(seed)
            z = rng.standard_normal((n, p)) @ c.T
            noise = sigma * rng.standard_normal((n, k * d))
            gram = z.T @ z / n
            noise_cross = noise.T @ z / n
            inv_sqrt = sym_power(gram, -0.5)
            fits = {}
            for decay, (t, info) in tasks.items():
                fits[decay] = evaluate_fit(
                    t, basis, info["oracle_sigma_at_bottleneck_rank"], gram, noise_cross, inv_sqrt, k
                )
            flat = fits[1.0]["excess_risk"]
            for decay, fit in fits.items():
                rows.append({
                    "experiment": "predictive_isotropy", "seed": seed, **base,
                    **tasks[decay][1], **fit, "flat_excess_risk": flat,
                    "risk_gap": fit["excess_risk"] - flat,
                })

    frame = pd.DataFrame(rows)
    output = Path(output_path)
    output.parent.mkdir(parents=True, exist_ok=True)
    frame.to_csv(output, index=False)
    return frame


if __name__ == "__main__":
    args = parse_args(
        ROOT / "configs" / "predictive_isotropy.yaml",
        ROOT / "results" / "exp_predictive_isotropy.csv",
    )
    run(args.config, args.output)
