# Lean 4 proofs for the JEPA isotropy paper

| Paper | Lean | Status |
|---|---|---|
| Proposition 3.1, Lemma A.2 | `rrr_isMinOn`, `erm_isMinOn` | Proved |
| Lemma 3.2 | `rank_rrr` | Proved |
| Proposition 3.4 | `rank_growth_mono`, `rank_growth_strict` | Proved |
| Corollary 3.5 | `saturation` | Proved |
| Proposition 3.8 | `heterogeneity_identifiability` | Proved |
| Proposition 3.9 | `capacity_decomposition` | Proved |
| Corollary 3.10 | `feature_gain`, `oracle_feature_gain` | Proved |
| Lemma 3.11 | `excess_risk_erm` | Proved |
| Proposition 3.12 | `postSaturation_risk`, `exists_risk_guarantees_whp` | Proved on the event, and with probability `1 - δ` |
| Theorem 3.16 | `oracle_inequality`, `exists_risk_guarantees_whp` | Proved on the event, and with probability `1 - δ` |
| Lemma 4.1 | `predictive_isotropy_iff` | Proved |
| Theorem 4.2 | `postSaturation_optimal`, `oracle_optimal`, `exists_isotropic` | Proved |
| Proposition 4.3, second claim | `isotropy_minimizes_expected_risk` | Proved |
| Proposition 4.3, gap above the minimum at rank `d` | `isotropy_gap_limit` | Proved |
| Lemma 4.4 | `gauge_invariance` | Proved |
| Theorem 4.5 | `subsumes_cov_isotropy` | Proved |
| Theorem 4.6 | `subsumes_gaussian_isotropy` | Proved |
| Corollary 4.7 | `linear_gauss` | Proved |
| Proposition 4.8 | `weight_decay_isotropy`, `weight_decay_gaussian` | Proved |
| Lemma C.1, Part 1 | `truncation_expansion` | Proved, with constants 14 and 160 |
| Proposition 4.3, Regime 3 | `noise_scale_bound` | Proved |
| Lemma C.1, Part 2 | `weighted_expansion` | Proved |
| Lemma C.2 | `integral_trace_inv`, `integral_trace_inv_sub`, `integral_norm_inv_pow_le`, `integral_second` | Proved |
| Lemma C.3 | `risk_formula` | Proved |
| Proposition 4.3, first claim | `risk_gap` | Proved |
| Lemma C.5 | `residual_bound` | Proved |
| Theorem C.6 | `soft_balancing_erm`, `balance_eq_svd` | Proved |
| Representation of `r_n(T)` | `erm_risk`, `population_risk`, `expRisk_spectrum` | Proved |
| Lemma A.11 | `gaussian_max_entropy` | Proved |
| Lemma A.12 | `trace_constrained_max_entropy` | Proved |
| Effective-rank inequality of Koltchinskii and Lounici (2017), cited in Lemma A.4 | `effRankInequality` | Proved |
| Lemma A.4 | `exists_cross_covariance_noise` | Proved |
| Corollary A.5 | `exists_whitened_envelope` | Proved |
| Corollary A.6 | `exists_whitening_envelope` | Proved |
| Corollary A.7 | `exists_effective_noise` | Proved |
| Corollary A.8 | `balancing_factor`, `balancing_added_block` | Proved |
| Lemma A.9 | `erm_minimizes`, `erm_whitening_noise` | Proved |
| Lemma A.10 | `wedin` | Proved |
| Lemma C.4 | `interior_flat_optimal` | Proved |

Every numbered result of the paper has a proof here, and no result from the literature is assumed.

## What the statements cover

- **Indexing.** Eigenvalues and singular values are indexed from `0`, so `lam T 0` is `λ₁(H_K)` and `sing T r` is `σ_{r+1}(T_K)`.
- **Singular vectors.** `IsRightSVD T V` says that the columns of `V` are right singular vectors of `T` in decreasing order. Every result holds for every such `V`, also when singular values tie. `exists_isRightSVD` shows that one exists.
- **Events.** Proposition 3.12 and Theorem 3.16 take the two bounds that define the event as hypotheses. `exists_risk_guarantees_whp` adds the probability of the event.
- **Effective-rank inequality.** `EffRankInequality` states the inequality and `effRankInequality` proves it, with a constant that depends only on the sub-Gaussian constant. That constant is relative to the variance: `⟨u, X⟩` has variance proxy `κ E⟨u, X⟩²` for every `u`.
- **Matrix roots.** `Roots` collects `Σ_ZZ^{1/2}` and `F̂^{1/2}`. `exists_roots` shows that they exist when both second moments are positive definite.
- **Proof routes.** Three Lean proofs take a different route from the paper. Lemma C.1 uses exact matrix identities, Lemma C.4 interpolates the risk along lines through the flat target, and Theorem 4.6 builds the gauge from distribution functions.
- **Data model of Section C.10.** `targets` and `IsERM` define the samples and the ERM as any minimizer of the empirical risk over rank at most `d`. The dimensions are `m = K d` and `p = D_x`.
- Best rank-`r` approximation, Weyl's inequality and the Wedin-type bound are proved here because Mathlib does not contain them.

## Build

```
lake exe cache get
lake build
lake env lean Axioms.lean
```

The last command lists the axioms behind each theorem: `propext`, `Classical.choice` and `Quot.sound`, which are the standard axioms of Lean. No proof uses `sorry`.
