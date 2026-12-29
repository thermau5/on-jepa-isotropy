"""Numerical checks for the fixed-trace Gaussian experiment."""

import numpy as np
import yaml

from experiments.exp_predictive_isotropy import evaluate_fit, run
from models.rrr import reduced_rank_fit


def test_moment_fit_matches_direct_regression():
    rng = np.random.default_rng(8)
    n, p, d, k = 80, 9, 3, 4
    basis = np.linalg.qr(rng.normal(size=(p, d)))[0]
    t = rng.normal(size=(k * d, d)) @ basis.T
    z = rng.normal(size=(n, p))
    noise = 0.25 * rng.normal(size=(n, k * d))
    y = z @ t.T + noise
    gram = z.T @ z / n
    _, s, vt = np.linalg.svd(z, full_matrices=False)
    inv_sqrt = (vt.T * (np.sqrt(n) / s)) @ vt
    sigma_min = np.linalg.svd(t, compute_uv=False)[d - 1]
    metrics = evaluate_fit(t, basis, sigma_min, gram, noise.T @ z / n, inv_sqrt, k)
    direct = reduced_rank_fit(z, y, d, ridge=0)
    np.testing.assert_allclose(metrics["excess_risk"], np.linalg.norm(direct - t, "fro") ** 2 / k)
    operator = (y.T @ z / n) @ inv_sqrt
    np.testing.assert_allclose(metrics["operator_error_op"], np.linalg.norm(operator - t, 2))
    top = np.linalg.svd(operator, full_matrices=False)[2][:d]
    np.testing.assert_allclose(
        metrics["theorem_subspace_error"], np.linalg.norm(top.T @ top - basis @ basis.T, 2)
    )
    assert metrics["theorem_subspace_error"] <= metrics["empirical_subspace_bound_clipped"] <= 1


def test_paired_risk_and_leading_term(tmp_path):
    config = tmp_path / "sweep.yaml"
    settings = {
        "n_train": 100, "n_draws": 3, "design_seed": 90, "context_dim": 8, "r_star": 8,
        "K": 2, "target_dim": 3, "d": 3, "sigma_z": 0, "sigma_y": 0.25, "spectrum_trace": 7,
    }
    config.write_text(yaml.safe_dump({
        "base": settings, "sweep": {"spectrum_decay": [0.5, 1.0]}
    }), encoding="utf8")
    result = run(config, tmp_path / "out.csv")
    flat = result[result.spectrum_decay == 1.0].set_index("seed")
    other = result[result.spectrum_decay == 0.5].set_index("seed")
    assert len(flat) == len(other) == 3
    np.testing.assert_allclose(flat["risk_gap"], 0)
    np.testing.assert_allclose(flat["leading_risk_gap"], 0, atol=1e-18)
    np.testing.assert_allclose(other["risk_gap"], other["excess_risk"] - flat["excess_risk"])
    np.testing.assert_allclose(other["relative_gap_sq"], 0.25)
    # Eigenvalues 4, 2, 1. The isotropic reciprocal sum is d^2 / trace.
    expected = 3 * 3 * (2 - 1) * (8 - 3) * 0.25**4 / (2 * 100**2) * (1/4 + 1/2 + 1 - 9/7)
    np.testing.assert_allclose(other["leading_risk_gap"], expected)
