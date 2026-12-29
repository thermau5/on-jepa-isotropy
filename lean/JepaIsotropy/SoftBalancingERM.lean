import JepaIsotropy.SoftBalancingTheorem
import JepaIsotropy.GramMoments
import JepaIsotropy.ERM

/-!
# Theorem C.6 for the ERM on the data

`erm_rule_risk` derives the coefficient risk of a corrected ERM from the samples
`Y_k = T Z_k + σ e_k`, as `erm_risk` does for the ERM itself.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder

variable {m p n d : ℕ}

/-- The coefficient risk `E ‖F(B̂) - T‖_F²` of a measurable rule `F` applied to the ERM. -/
theorem erm_rule_risk {C₁ C₂ : ℝ} {n₀ : ℕ} (hG : GramMoments p d C₁ C₂ n₀) (hdp : d ≤ p)
    (hn : n₀ ≤ n) {F : Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ}
    (hF : Measurable fun x : Vec m p => ofM (F (toM x)))
    {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x)) (T : Matrix (Fin m) (Fin p) ℝ)
    {σ : ℝ} (hσ : 0 < σ)
    {B : (Fin n → EuclideanSpace ℝ (Fin p)) → Vec m n → Matrix (Fin m) (Fin p) ℝ}
    (hB : ∀ z e, IsERM d z (targets T σ z e) (B z e)) :
    ∫⁻ z, ∫⁻ e, ENNReal.ofReal (frobSq (F (B z e) - T)) ∂(stdGaussian (Vec m n)) ∂(rows n p)
      = coefRisk F t T n (σ ^ 2 / n) := by
  have hn0 : 0 < n := by have := hG.pos; omega
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hv : 0 < σ ^ 2 / (n : ℝ) := by positivity
  have hs : √(σ ^ 2 / (n : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  refine lintegral_congr_ae ?_
  filter_upwards [ae_root hG hdp hn] with z hr
  have hW := whit_orth hn0 hr
  set S := CFC.sqrt (gramOf z) with hS
  have hmap : (stdGaussian (Vec m n)).map (lr (1 : Matrix (Fin m) (Fin m) ℝ) (whit z))
      = stdGaussian (Vec m p) := by
    refine map_coisometry _ fun x => ?_
    rw [adjoint_lr, Matrix.transpose_one]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_eq, norm_sq_eq, toM_lr, Matrix.one_mul, frobSq_mul_frame hW]
  have hd := ae_differentiable_shift d (ofM (T * S)) hs
  set f : Vec m p → ENNReal := fun g => ENNReal.ofReal
    (‖ofM (F (toM (lr (1 : Matrix (Fin m) (Fin m) ℝ) S⁻¹
      (grad (lowRank d) (ofM (T * S) + √(σ ^ 2 / n) • g))))) - ofM T‖ ^ 2) with hf
  have hfm : Measurable f := by
    have h1 : Measurable fun g : Vec m p => grad (lowRank d) (ofM (T * S) + √(σ ^ 2 / n) • g) :=
      (measurable_grad _).comp (by fun_prop)
    exact ((hF.comp ((ContinuousLinearMap.continuous _).measurable.comp h1)).sub_const _).norm.pow_const 2
      |>.ennreal_ofReal
  have e0 : ∀ A : Matrix (Fin m) (Fin p) ℝ, frobSq (A - T) = ‖ofM A - ofM T‖ ^ 2 := fun A => by
    rw [norm_sq_eq, toM_sub, toM_ofM, toM_ofM]
  have e1 : ∫⁻ g, ENNReal.ofReal (frobSq (F (ermFit t T (σ ^ 2 / n) (gramOf z) g) - T))
      ∂(stdGaussian (Vec m p)) = ∫⁻ g, f g ∂(stdGaussian (Vec m p)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hd] with g hg
    simp only [hf, ermFit]
    rw [e0, ← (ht _).grad_eq hg, toM_lr, Matrix.one_mul]
  rw [e1, ← hmap, lintegral_map hfm (ContinuousLinearMap.continuous _).measurable]
  have hd' : ∀ᵐ e ∂(stdGaussian (Vec m n)), DifferentiableAt ℝ (pot (lowRank d))
      (ofM (T * S) + √(σ ^ 2 / n) • lr (1 : Matrix (Fin m) (Fin m) ℝ) (whit z) e) := by
    rw [← hmap] at hd
    exact ae_of_ae_map (ContinuousLinearMap.continuous _).measurable.aemeasurable hd
  refine lintegral_congr_ae ?_
  filter_upwards [hd'] with e he
  simp only [hf]
  rw [e0, ((hB z e).isBest hn0 hr hσ.le).grad_eq he, toM_lr, Matrix.one_mul, toM_ofM,
    Matrix.mul_assoc, hr.inv, Matrix.mul_one]

/-- **Theorem C.6 (fixed-task benefit of soft spectral balancing).**  For every ERM `B̂` on the data
and all `n ≥ N`, the balanced ERM at strength `c_*` has a lower coefficient risk than `B̂`. -/
theorem soft_balancing_erm (hd : 2 ≤ d) (hdm : d < m) (hdp : d < p)
    {T : Matrix (Fin m) (Fin p) ℝ} (hT : T.rank = d) {σ : ℝ} (hσ : 0 < σ)
    (hζ : balDev d T < balRadius m p d) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∀ B : (Fin n → EuclideanSpace ℝ (Fin p)) → Vec m n → Matrix (Fin m) (Fin p) ℝ,
        (∀ z e, IsERM d z (targets T σ z e) (B z e)) →
        ∫⁻ z, ∫⁻ e, ENNReal.ofReal
            (frobSq (balance (balStrength m p d) (σ ^ 2 / n) (B z e) - T))
            ∂(stdGaussian (Vec m n)) ∂(rows n p)
          < ∫⁻ z, ∫⁻ e, ENNReal.ofReal (frobSq (B z e - T))
            ∂(stdGaussian (Vec m n)) ∂(rows n p) := by
  obtain ⟨N, hN⟩ := soft_balancing hd hdm hdp hT hσ hζ
  obtain ⟨C₁, C₂, n₀, -, hG⟩ := exists_gramMoments (by omega : 0 < d) hdp
  refine ⟨max N n₀, fun n hn B hB => ?_⟩
  have hn2 : n₀ ≤ n := (le_max_right _ _).trans hn
  have hn' : (0 : ℝ) < n := by
    have := hG.pos
    exact_mod_cast (by omega : 0 < n)
  have hv : 0 < σ ^ 2 / (n : ℝ) := by positivity
  have hc : 0 ≤ balStrength m p d := by
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h3 : (2 : ℝ) / d ≤ 1 := (div_le_one (by linarith)).2 h2
    have h4 : 0 ≤ balC d := by rw [balC]; linarith
    exact div_nonneg (sq_nonneg _) h4
  choose t ht using fun x : Vec m p => exists_best (m := m) (p := p) d x
  have h := erm_rule_risk (F := id) hG hdp.le hn2 measurable_id ht T hσ hB
  simp only [id_eq] at h
  rw [erm_rule_risk hG hdp.le hn2 (measurable_balRule hc hv) ht T hσ hB, h]
  exact hN n ((le_max_left _ _).trans hn) t ht

end JepaIsotropy
