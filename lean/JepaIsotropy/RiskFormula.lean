import JepaIsotropy.Weighted
import JepaIsotropy.GramMoments
import JepaIsotropy.ERM

/-!
# Lemma C.3 without inputs, and the first claim of Proposition 4.3
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder

variable {m p d : ℕ}

/-- **Lemma C.1, Part 2**, in the form that Lemma C.3 uses. -/
theorem exists_weightedBound (hd : 0 < d) (hdm : d < m) (hdp : d < p) :
    ∃ C, 0 ≤ C ∧ WeightedBound m p d C := by
  obtain ⟨C, hC, h⟩ := weighted_expansion hd hdm hdp
  exact ⟨C, hC, h⟩

/-- **Lemma C.3 and the first claim of Proposition 4.3.**  For every target `T` of rank at most `d`
whose first `d` eigenvalues are at least `s > 0`,
`|r_n(T) - A_n - v² c_n ∑ 1/λ_i| ≤ C v³ / s²` with `v = σ²/n`.  The constants depend only on
`m, p, d`. -/
theorem risk_formula (hd : 0 < d) (hdm : d < m) (hdp : d < p) :
    ∃ C, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : Vec m p → Vec m p, (∀ x, IsBest (lowRank d) x (t x)) →
      ∀ σ : ℝ, 0 < σ → ∀ T : Matrix (Fin m) (Fin p) ℝ, T.rank ≤ d → ∀ s > 0,
        (∀ i < d, s ≤ lam T i) → expRisk t T n (σ ^ 2 / n) ≠ ⊤ ∧
          |(expRisk t T n (σ ^ 2 / n)).toReal - meanA m p d σ n
              - (σ ^ 2 / n) ^ 2 * meanC m p d n * ∑ i : Fin d, (lam T i)⁻¹|
            ≤ C * (σ ^ 2 / n) ^ 3 / s ^ 2 := by
  obtain ⟨C, hC, hW⟩ := exists_weightedBound hd hdm hdp
  obtain ⟨C₁, C₂, n₀, hC₁, hG⟩ := exists_gramMoments hd hdp
  refine ⟨C * C₁, mul_nonneg hC hC₁, n₀, fun n hn t ht σ hσ T hT s hs hl => ?_⟩
  have hn0 : (0 : ℝ) < n := by
    have := hG.pos
    exact_mod_cast (by omega : 0 < n)
  have hv : 0 < σ ^ 2 / (n : ℝ) := by positivity
  refine ⟨expRisk_ne_top hG hdp.le ht hn hT hv, ?_⟩
  rw [expRisk_spectrum hdm.le ht hT n hv]
  exact value_expansion hC hW hG hd hdm.le hdp.le ht hσ hn hs fun i => hl i i.2

/-- `c_n = 3 a_⊥ b_⊥ + O(1/n)`. -/
lemma meanC_near {C₁ C₂ : ℝ} {n₀ n : ℕ} (hG : GramMoments p d C₁ C₂ n₀) (hd : 0 < d) (hdm : d ≤ m)
    (hn : n₀ ≤ n) :
    |meanC m p d n - 3 * ((m - d) * (p - d))| ≤ ((m : ℝ) - d) / d * (C₂ / n) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have ha : (0 : ℝ) ≤ ((m : ℝ) - d) / d := div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hdm)) hd'.le
  have e : meanC m p d n - 3 * ((m - d) * (p - d)) = ((m : ℝ) - d) / d
      * (∫ z, ∑ i : Fin d, coef d ((p : ℝ) - d) (gramOf z) i ∂(rows n p) - 3 * (p - d) * d) := by
    rw [meanC]; field_simp
  rw [e, abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (hG.second n hn).2 ha

/-- **First claim of Proposition 4.3** (display (eq:iso_gap), times `K`): with `A_n` independent of
`T`, `r_n(T) = A_n + 3 (m - d) (p - d) σ⁴ / n² ∑ 1/λ_i + O(n⁻³)`.  In the paper `m = K d` and
`p = D_x`, so the coefficient is `3 d (K - 1) (D_x - d) σ⁴ / n²`. -/
theorem risk_gap (hd : 0 < d) (hdm : d < m) (hdp : d < p) {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : Vec m p → Vec m p, (∀ x, IsBest (lowRank d) x (t x)) →
      ∀ T : Matrix (Fin m) (Fin p) ℝ, T.rank ≤ d → (∀ i < d, s ≤ lam T i) →
        |(expRisk t T n (σ ^ 2 / n)).toReal - meanA m p d σ n
            - 3 * (((m : ℝ) - d) * (p - d)) * σ ^ 4 / n ^ 2 * ∑ i : Fin d, (lam T i)⁻¹| ≤ C / n ^ 3 := by
  obtain ⟨C, hC, n₁, h⟩ := risk_formula hd hdm hdp
  obtain ⟨C₁, C₂, n₂, hC₁, hG⟩ := exists_gramMoments hd hdp
  refine ⟨C * σ ^ 6 / s ^ 2 + σ ^ 4 * (((m : ℝ) - d) / d * C₂) * (d * s⁻¹), max n₁ n₂,
    fun n hn t ht T hT hl => ?_⟩
  have hn1 := (le_max_left _ _).trans hn
  have hn2 := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by
    have := hG.pos
    exact_mod_cast (by omega : 0 < n)
  have h1 := (h n hn1 t ht σ hσ T hT s hs hl).2
  have h2 := meanC_near (m := m) hG hd hdm.le hn2
  set S := ∑ i : Fin d, (lam T i)⁻¹ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => inv_nonneg.2 (lam_nonneg T i)
  have hS1 : S ≤ d * s⁻¹ := by
    calc S ≤ ∑ _i : Fin d, s⁻¹ := Finset.sum_le_sum fun i _ => inv_anti₀ hs (hl i i.2)
      _ = _ := by simp
  have h3 : |(σ ^ 2 / n) ^ 2 * (meanC m p d n - 3 * ((m - d) * (p - d))) * S|
      ≤ (σ ^ 2 / n) ^ 2 * (((m : ℝ) - d) / d * (C₂ / n)) * (d * s⁻¹) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hS0, abs_of_nonneg (by positivity)]
    refine mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) hS1 hS0 ?_
    exact mul_nonneg (by positivity) ((abs_nonneg _).trans h2)
  have e : (expRisk t T n (σ ^ 2 / n)).toReal - meanA m p d σ n
      - 3 * (((m : ℝ) - d) * (p - d)) * σ ^ 4 / n ^ 2 * S
      = ((expRisk t T n (σ ^ 2 / n)).toReal - meanA m p d σ n
          - (σ ^ 2 / n) ^ 2 * meanC m p d n * S)
        + (σ ^ 2 / n) ^ 2 * (meanC m p d n - 3 * ((m - d) * (p - d))) * S := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add h1 h3).trans (le_of_eq ?_))
  field_simp

end JepaIsotropy
