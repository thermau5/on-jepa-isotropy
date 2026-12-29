import JepaIsotropy.EffRank

/-!
# The noise bounds and risk guarantees without a cited hypothesis

Lemma A.4, Corollaries A.5 to A.7 and the high-probability versions of Proposition 3.12 and
Theorem 3.16, with a constant `C ≥ 1` that depends only on the sub-Gaussian constant `κ`.  They
follow from the versions in `Noise.lean` and `effRankInequality`.
-/

namespace JepaIsotropy

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

/-- **Lemma A.4 (joint-covariance control of cross-covariance noise).** -/
theorem exists_cross_covariance_noise (κ : NNReal) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {m p n : ℕ} {Ω₀ Ω : Type} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
      {μ₀ : Measure Ω₀} {μ : Measure Ω} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
      {Y0 : Ω₀ → Fin m → ℝ} {Z0 : Ω₀ → Fin p → ℝ}
      {Y : Fin n → Ω → Fin m → ℝ} {Z : Fin n → Ω → Fin p → ℝ} {δ : ℝ},
      0 < n → IsSubGaussian κ μ₀ (joint Y0 Z0) →
      IsSample μ₀ μ (joint Y0 Z0) (fun i => joint (Y i) (Z i)) → 0 < δ → δ < 1 →
      μ {ω | etaKL C (moment μ₀ (joint Y0 Z0) (joint Y0 Z0)) n δ <
        ‖moment (empirical n) (fun i => Y i ω) (fun i => Z i ω) - moment μ₀ Y0 Z0‖}
        ≤ ENNReal.ofReal δ := by
  obtain ⟨C, hC, hKL⟩ := effRankInequality κ
  exact ⟨C, hC, fun hn hU hS hδ hδ1 => cross_covariance_noise hKL hn hU hS hδ hδ1⟩

/-- **Corollary A.5 (whitened-operator envelope).** -/
theorem exists_whitened_envelope (κ : NNReal) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {m p n : ℕ} {Ω₀ Ω : Type} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
      {μ₀ : Measure Ω₀} {μ : Measure Ω} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
      {Y0 : Ω₀ → Fin m → ℝ} {Z0 : Ω₀ → Fin p → ℝ}
      {Y : Fin n → Ω → Fin m → ℝ} {Z : Fin n → Ω → Fin p → ℝ}
      {R : Matrix (Fin p) (Fin p) ℝ} {δ : ℝ},
      0 < n → 0 < p → IsSubGaussian κ μ₀ (joint Y0 Z0) →
      IsSample μ₀ μ (joint Y0 Z0) (fun i => joint (Y i) (Z i)) → Rᵀ = R → IsUnit R.det →
      0 < δ → δ < 1 →
      μ {ω | etaT C (moment μ₀ (joint Y0 Z0) (joint Y0 Z0)) R n δ <
        ‖sampleT (fun i => Y i ω) (fun i => Z i ω) R - whitenedOLS μ₀ Y0 Z0 R‖}
        ≤ ENNReal.ofReal δ := by
  obtain ⟨C, hC, hKL⟩ := effRankInequality κ
  exact ⟨C, hC, fun hn hp hU hS hRs hR hδ hδ1 =>
    whitened_envelope hKL hn hp hU hS hRs hR hδ hδ1⟩

/-- **Corollary A.6 (whitening-error envelope).** -/
theorem exists_whitening_envelope (κ : NNReal) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p n : ℕ} {Ω₀ Ω : Type} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
      {μ₀ : Measure Ω₀} {μ : Measure Ω} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
      {Z0 : Ω₀ → Fin p → ℝ} {Z : Fin n → Ω → Fin p → ℝ}
      {R : Matrix (Fin p) (Fin p) ℝ} {δ : ℝ},
      0 < n → 0 < p → (∀ j, MemLp (fun ω => Z0 ω j) 2 μ₀) →
      IsSubGaussian κ μ₀ (fun ω => R⁻¹ *ᵥ Z0 ω) → IsSample μ₀ μ Z0 Z → Rᵀ = R →
      IsUnit R.det → R * R = moment μ₀ Z0 Z0 → 0 < δ → δ < 1 → etaZ C p n δ ≤ 1 / 2 →
      μ {ω | 2 * etaZ C p n δ <
        ‖R * (moment (empirical n) (fun i => Z i ω) (fun i => Z i ω))⁻¹ * R - 1‖}
        ≤ ENNReal.ofReal δ := by
  obtain ⟨C, hC, hKL⟩ := effRankInequality κ
  exact ⟨C, hC, fun hn hp hZ0 hZt hS hRs hR hRR hδ hδ1 hη =>
    whitening_envelope hKL hn hp hZ0 hZt hS hRs hR hRR hδ hδ1 hη⟩

/-- **Corollary A.7 (effective noise level).**  Both events hold with probability at least
`1 - δ`, and the effective noise level is at most `18 C √(r_rel log(2e/δ) / n) ≤ 1`. -/
theorem exists_effective_noise (κ : NNReal) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {m p n : ℕ} {Ω₀ Ω : Type} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
      {μ₀ : Measure Ω₀} {μ : Measure Ω} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
      {Y0 : Ω₀ → Fin m → ℝ} {Z0 : Ω₀ → Fin p → ℝ}
      {Y : Fin n → Ω → Fin m → ℝ} {Z : Fin n → Ω → Fin p → ℝ}
      {R : Matrix (Fin p) (Fin p) ℝ} {δ : ℝ},
      0 < n → 0 < p → IsSubGaussian κ μ₀ (joint Y0 Z0) →
      IsSubGaussian κ μ₀ (fun ω => R⁻¹ *ᵥ Z0 ω) →
      IsSample μ₀ μ (joint Y0 Z0) (fun i => joint (Y i) (Z i)) → Rᵀ = R → IsUnit R.det →
      R * R = moment μ₀ Z0 Z0 → whitenedOLS μ₀ Y0 Z0 R ≠ 0 → 0 < δ → δ < 1 →
      (18 * C) ^ 2 * (relRank (moment μ₀ (joint Y0 Z0) (joint Y0 Z0)) R
        (whitenedOLS μ₀ Y0 Z0 R) * Real.log (2 * Real.exp 1 / δ)) ≤ n →
      μ {ω | ¬ (‖sampleT (fun i => Y i ω) (fun i => Z i ω) R - whitenedOLS μ₀ Y0 Z0 R‖
            ≤ rhoN C (moment μ₀ (joint Y0 Z0) (joint Y0 Z0)) R (whitenedOLS μ₀ Y0 Z0 R) n δ
              * ‖whitenedOLS μ₀ Y0 Z0 R‖ ∧
          ‖R * (moment (empirical n) (fun i => Z i ω) (fun i => Z i ω))⁻¹ * R - 1‖
            ≤ epsN C p n δ)} ≤ ENNReal.ofReal δ ∧
      rhoN C (moment μ₀ (joint Y0 Z0) (joint Y0 Z0)) R (whitenedOLS μ₀ Y0 Z0 R) n δ
          + 4 * epsN C p n δ
        ≤ 18 * C * √(relRank (moment μ₀ (joint Y0 Z0) (joint Y0 Z0)) R (whitenedOLS μ₀ Y0 Z0 R)
            * Real.log (2 * Real.exp 1 / δ) / n) ∧
      18 * C * √(relRank (moment μ₀ (joint Y0 Z0) (joint Y0 Z0)) R (whitenedOLS μ₀ Y0 Z0 R)
            * Real.log (2 * Real.exp 1 / δ) / n) ≤ 1 := by
  obtain ⟨C, hC, hKL⟩ := effRankInequality κ
  exact ⟨C, hC, fun hn hp hU hZt hS hRs hR hRR hT hδ hδ1 hnn =>
    effective_noise hKL hC hn hp hU hZt hS hRs hR hRR hT hδ hδ1 hnn⟩

/-- **Proposition 3.12 and Theorem 3.16 with probability at least `1 - δ`.**  Outside a set of
probability at most `δ` the sample second moment is invertible, and every valid choice of the
root `G` and the singular vectors `Vh` gives both guarantees. -/
theorem exists_risk_guarantees_whp (κ : NNReal) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K d : ℕ) {m p n : ℕ} {Ω₀ Ω : Type} [MeasurableSpace Ω₀]
      [MeasurableSpace Ω] {μ₀ : Measure Ω₀} {μ : Measure Ω} [IsProbabilityMeasure μ₀]
      [IsProbabilityMeasure μ] {Y0 : Ω₀ → Fin m → ℝ} {Z0 : Ω₀ → Fin p → ℝ}
      {Y : Fin n → Ω → Fin m → ℝ} {Z : Fin n → Ω → Fin p → ℝ}
      {R : Matrix (Fin p) (Fin p) ℝ} {δ : ℝ},
      0 < n → 0 < p → IsSubGaussian κ μ₀ (joint Y0 Z0) →
      IsSubGaussian κ μ₀ (fun ω => R⁻¹ *ᵥ Z0 ω) →
      IsSample μ₀ μ (joint Y0 Z0) (fun i => joint (Y i) (Z i)) → Rᵀ = R → IsUnit R.det →
      R * R = moment μ₀ Z0 Z0 → whitenedOLS μ₀ Y0 Z0 R ≠ 0 → 0 < δ → δ < 1 →
      (18 * C) ^ 2 * (relRank (moment μ₀ (joint Y0 Z0) (joint Y0 Z0)) R
        (whitenedOLS μ₀ Y0 Z0 R) * Real.log (2 * Real.exp 1 / δ)) ≤ n →
      ∃ ρbar ≤ 18 * C * √(relRank (moment μ₀ (joint Y0 Z0) (joint Y0 Z0)) R
          (whitenedOLS μ₀ Y0 Z0 R) * Real.log (2 * Real.exp 1 / δ) / n),
        μ {ω | ¬ (IsUnit (moment (empirical n) (fun i => Z i ω) (fun i => Z i ω)).det ∧
          ∀ G Vh, Roots μ₀ Z0 (fun i => Z i ω) R G →
            ((whitenedOLS μ₀ Y0 Z0 R).rank ≤ d →
              IsRightSVD (sampleT (fun i => Y i ω) (fun i => Z i ω) R * G) Vh →
              risk K μ₀ Y0 Z0 (erm (fun i => Y i ω) (fun i => Z i ω) R G Vh d)
                ≤ oracleRisk K μ₀ Y0 Z0 R d
                  + postSaturationGuarantee d K ρbar (whitenedOLS μ₀ Y0 Z0 R)) ∧
            ∀ r, 0 < r → ρbar < relGap r (whitenedOLS μ₀ Y0 Z0 R) →
              IsRightSVD (sampleT (fun i => Y i ω) (fun i => Z i ω) R * G) Vh →
              risk K μ₀ Y0 Z0 (erm (fun i => Y i ω) (fun i => Z i ω) R G Vh r)
                ≤ oracleRisk K μ₀ Y0 Z0 R r
                  + oracleGuarantee r K ρbar (whitenedOLS μ₀ Y0 Z0 R))}
          ≤ ENNReal.ofReal δ := by
  obtain ⟨C, hC, hKL⟩ := effRankInequality κ
  exact ⟨C, hC, fun K d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn hp hU hZt hS hRs hR hRR hT hδ hδ1
    hnn => risk_guarantees_whp K d hKL hC hn hp hU hZt hS hRs hR hRR hT hδ hδ1 hnn⟩

end JepaIsotropy
