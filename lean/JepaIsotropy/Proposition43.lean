import JepaIsotropy.Interior

/-!
# Proposition 4.3

The second claim, for the ERM on the data and without inputs.  In the paper `m = K d` with `K ≥ 2`
and `p = D_x > d`.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder

variable {m p d : ℕ}

/-- All inputs of the three regimes hold. -/
theorem exists_regimeInputs (hd : 0 < d) (hdm : d < m) (hdp : d < p) {σ τ : ℝ} (hσ : 0 < σ)
    (hτ : 0 < τ) {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x)) :
    ∃ C C₁ C₂ n₀, 0 ≤ C ∧ GramMoments p d C₁ C₂ n₀ ∧
      RegimeInputs d τ σ (d * ((m : ℝ) + p - d)) (((m : ℝ) - d) * (p - d))
        (fun n l => (expRisk t (diagT m p l) n (σ ^ 2 / n)).toReal)
        (meanA m p d σ) (meanC m p d) C n₀ := by
  obtain ⟨C, hC, hW⟩ := exists_weightedBound hd hdm hdp
  obtain ⟨C₁, C₂, n₀, hC₁, hG⟩ := exists_gramMoments hd hdp
  exact ⟨C * C₁, C₁, C₂, n₀, mul_nonneg hC hC₁, hG,
    regimeInputs hC hW hG hd hdm hdp ht hσ (interior_gap hC hW hG hd hdm hdp ht hσ hτ)⟩

/-- The expected squared error `r_n(T)` of an ERM rule `B` on `n` samples. -/
noncomputable def ermRisk {n : ℕ} (T : Matrix (Fin m) (Fin p) ℝ)
    (B : (Fin n → EuclideanSpace ℝ (Fin p)) → Vec m n → Matrix (Fin m) (Fin p) ℝ) : ENNReal :=
  ∫⁻ z, ∫⁻ e, ENNReal.ofReal (frobSq (B z e - T)) ∂(stdGaussian (Vec m n)) ∂(rows n p)

/-- **Proposition 4.3 (predictive isotropy minimizes the expected risk), second claim.**  There is
one `N` such that for every `n ≥ N`, every isotropic target `T₀` and every target `T` of rank at most
`d` with the same trace `τ`, the ERM has the smaller expected excess risk at `T₀`, with equality
exactly when the spectrum of `T` is flat. -/
theorem isotropy_minimizes_expected_risk (hd : 0 < d) (hdm : d < m) (hdp : d < p) {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ T₀ T : Matrix (Fin m) (Fin p) ℝ, T₀.rank ≤ d → T.rank ≤ d →
      (gram T₀).trace = τ → (gram T).trace = τ → (∀ i < d, lam T₀ i = τ / d) →
      ∀ B₀ B : (Fin n → EuclideanSpace ℝ (Fin p)) → Vec m n → Matrix (Fin m) (Fin p) ℝ,
        (∀ z e, IsERM d z (targets T₀ σ z e) (B₀ z e)) →
        (∀ z e, IsERM d z (targets T σ z e) (B z e)) →
        ermRisk T₀ B₀ ≠ ⊤ ∧ ermRisk T₀ B₀ ≤ ermRisk T B ∧
          (ermRisk T B = ermRisk T₀ B₀ ↔ ∀ i < d, lam T i = τ / d) := by
  choose t ht using fun x : Vec m p => exists_best (m := m) (p := p) d x
  obtain ⟨C, C₁, C₂, n₀, hC, hG, h⟩ := exists_regimeInputs hd hdm hdp hσ hτ ht
  obtain ⟨N, hN⟩ := flat_optimal_of_inputs hG hd hdm hdp ht hσ hτ hC h
  refine ⟨max N n₀, fun n hn T₀ T h₀ hT t₀ tT hflat B₀ B hB₀ hB => ?_⟩
  have hn2 : n₀ ≤ n := (le_max_right _ _).trans hn
  have e0 : ermRisk T₀ B₀ = expRisk t T₀ n (σ ^ 2 / n) := erm_risk hG hdp.le hn2 ht T₀ hσ hB₀
  have e1 : ermRisk T B = expRisk t T n (σ ^ 2 / n) := erm_risk hG hdp.le hn2 ht T hσ hB
  rw [e0, e1]
  exact hN n ((le_max_left _ _).trans hn) T₀ T h₀ hT t₀ tT hflat

/-- At a fixed spectrum of rank `d`, `n²` times the gap above the isotropic minimum tends to
`3 (m - d) (p - d) σ⁴ (∑ 1/λ_i - d²/τ)`. -/
theorem isotropy_gap_limit (hd : 0 < d) (hdm : d < m) (hdp : d < p) {σ τ : ℝ} (hσ : 0 < σ)
    (hτ : 0 < τ) {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x)) {l : Fin d → ℝ}
    (hl : l ∈ Spectra d τ) (hpos : ∀ i, 0 < l i) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ((expRisk t (diagT m p l) n (σ ^ 2 / n)).toReal
        - (expRisk t (diagT m p fun _ : Fin d => τ / d) n (σ ^ 2 / n)).toReal)) atTop
      (𝓝 (3 * (((m : ℝ) - d) * (p - d)) * σ ^ 4 * (∑ i, (l i)⁻¹ - d ^ 2 / τ))) := by
  obtain ⟨C, C₁, C₂, n₀, -, -, h⟩ := exists_regimeInputs hd hdm hdp hσ hτ ht
  exact gap_limit hd hτ h hl hpos

end JepaIsotropy
