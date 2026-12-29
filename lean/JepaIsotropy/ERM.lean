import JepaIsotropy.ExpectedRiskOptimal

/-!
# The ERM and the risk `r_n(T)` (Appendix C.10)

`n` samples `Y_k = T Z_k + σ e_k` with `Z_k ~ N(0, I_p)` and independent `e_k ~ N(0, I_m)`.  The ERM
is any minimizer of the empirical risk over matrices of rank at most `d`.  Its expected squared error
is `expRisk t T n (σ² / n)` for any choice `t` of the truncation, and its excess risk is that error.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder

variable {m p n d : ℕ}

/-- The targets `Yᵀ`, with the samples as columns. -/
def targets (T : Matrix (Fin m) (Fin p) ℝ) (σ : ℝ) (z : Fin n → EuclideanSpace ℝ (Fin p))
    (e : Vec m n) : Matrix (Fin m) (Fin n) ℝ := T * (dataM z)ᵀ + σ • toM e

/-- `B` minimizes the empirical risk `∑ k, ‖Y_k - B Z_k‖²` over rank at most `d`. -/
def IsERM (d : ℕ) (z : Fin n → EuclideanSpace ℝ (Fin p)) (Yt : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin p) ℝ) : Prop :=
  B.rank ≤ d ∧ ∀ B' : Matrix (Fin m) (Fin p) ℝ, B'.rank ≤ d →
    frobSq (Yt - B * (dataM z)ᵀ) ≤ frobSq (Yt - B' * (dataM z)ᵀ)

/-! ### The whitened data -/

/-- `Z Q^{-1/2} / √n`. -/
noncomputable def whit (z : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin n) (Fin p) ℝ :=
  (√(n : ℝ))⁻¹ • (dataM z * (CFC.sqrt (gramOf z))⁻¹)

section whit

variable {z : Fin n → EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}

lemma data_gram (hn : 0 < n) : (dataM z)ᵀ * dataM z = (n : ℝ) • gramOf z := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [gramOf, smul_smul, mul_inv_cancel₀ this, one_smul, gram]

lemma whit_orth (hn : 0 < n) (hr : Root (gramOf z) (CFC.sqrt (gramOf z)) (emb p d)) :
    (whit z)ᵀ * whit z = 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hss : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ * n = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hn'.le, inv_mul_cancel₀ hn'.ne']
  have e : (CFC.sqrt (gramOf z))⁻¹ * ((dataM z)ᵀ * dataM z) * (CFC.sqrt (gramOf z))⁻¹
      = (n : ℝ) • 1 := by
    rw [data_gram hn, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    nth_rewrite 2 [← hr.sq]
    rw [← Matrix.mul_assoc, hr.inv', Matrix.one_mul, hr.inv]
  calc (whit z)ᵀ * whit z = ((√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹)
        • ((CFC.sqrt (gramOf z))⁻¹ * ((dataM z)ᵀ * dataM z) * (CFC.sqrt (gramOf z))⁻¹) := by
        rw [whit, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.transpose_mul, hr.inv_symm]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [e, smul_smul, hss, one_smul]

lemma data_eq (hn : 0 < n) (hr : Root (gramOf z) (CFC.sqrt (gramOf z)) (emb p d)) :
    dataM z = √(n : ℝ) • (whit z * CFC.sqrt (gramOf z)) := by
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)).ne'
  rw [whit, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hs, one_smul, Matrix.mul_assoc, hr.inv',
    Matrix.mul_one]

/-- The empirical risk splits into a part without `C` and the distance to `A W`. -/
lemma frobSq_frame_split {W : Matrix (Fin n) (Fin p) ℝ} (hW : Wᵀ * W = 1)
    (A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin m) (Fin p) ℝ) :
    frobSq (A - C * Wᵀ) = frobSq (A * (1 - W * Wᵀ)) + frobSq (A * W - C) := by
  have hP : IsProj (W * Wᵀ) := by
    refine ⟨by rw [Matrix.transpose_mul, Matrix.transpose_transpose], ?_⟩
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ, hW, Matrix.one_mul]
  have e1 : (A - C * Wᵀ) * (W * Wᵀ) = (A * W - C) * Wᵀ := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc C, ← Matrix.mul_assoc Wᵀ, hW,
      Matrix.one_mul, Matrix.mul_assoc A]
  have e2 : (A - C * Wᵀ) * (1 - W * Wᵀ) = A * (1 - W * Wᵀ) := by
    have : C * Wᵀ * (1 - W * Wᵀ) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ, hW,
        Matrix.one_mul, sub_self]
    rw [Matrix.sub_mul, this, sub_zero]
  rw [frobSq_split _ hP, e1, e2, frobSq_mul_frame hW, add_comm]

lemma frobSq_smul' (c : ℝ) (A : Matrix (Fin m) (Fin p) ℝ) : frobSq (c • A) = c ^ 2 * frobSq A := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- **The whitened ERM is a best rank-`d` approximation of `T Q^{1/2} + √v G`.** -/
lemma IsERM.isBest (hn : 0 < n) (hr : Root (gramOf z) (CFC.sqrt (gramOf z)) (emb p d))
    {T B : Matrix (Fin m) (Fin p) ℝ} {σ : ℝ} (hσ : 0 ≤ σ) {e : Vec m n}
    (h : IsERM d z (targets T σ z e) B) :
    IsBest (lowRank d) (ofM (T * CFC.sqrt (gramOf z))
        + √(σ ^ 2 / n) • lr (1 : Matrix (Fin m) (Fin m) ℝ) (whit z) e)
      (ofM (B * CFC.sqrt (gramOf z))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hW := whit_orth hn hr
  have hdat := data_eq hn hr
  set S := CFC.sqrt (gramOf z) with hS
  set W := whit z with hWd
  have hv : √(σ ^ 2 / n) = σ / √n := by rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ]
  set X := ofM (T * S) + √(σ ^ 2 / n) • lr (1 : Matrix (Fin m) (Fin m) ℝ) W e with hX
  have hdt : (dataM z)ᵀ = √(n : ℝ) • (S * Wᵀ) := by
    rw [hdat, Matrix.transpose_smul, Matrix.transpose_mul, hr.symm]
  have hYW : targets T σ z e * W = √(n : ℝ) • toM X := by
    have e1 : toM X = T * S + (σ / √n) • (toM e * W) := by
      rw [hX, toM_add, toM_smul, toM_ofM, toM_lr, Matrix.one_mul, hv]
    rw [e1, targets, Matrix.add_mul, hdt, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc T,
      Matrix.mul_assoc S, hW, Matrix.mul_one, Matrix.smul_mul, smul_add, smul_smul,
      mul_div_cancel₀ _ hs.ne']
  have key : ∀ B' : Matrix (Fin m) (Fin p) ℝ, frobSq (targets T σ z e - B' * (dataM z)ᵀ)
      = frobSq (targets T σ z e * (1 - W * Wᵀ)) + n * ‖X - ofM (B' * S)‖ ^ 2 := by
    intro B'
    have e1 : B' * (dataM z)ᵀ = (√(n : ℝ) • (B' * S)) * Wᵀ := by
      rw [hdt, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [e1, frobSq_frame_split hW, hYW, ← smul_sub, frobSq_smul', Real.sq_sqrt hn'.le, norm_sq_eq,
      toM_sub, toM_ofM]
  refine ⟨ofM_mem ((Matrix.rank_mul_le_left _ _).trans h.1), fun y hy => ?_⟩
  have h1 := h.2 (toM y * S⁻¹) ((Matrix.rank_mul_le_left _ _).trans hy)
  have e2 : ofM (toM y * S⁻¹ * S) = y := by
    rw [Matrix.mul_assoc, hr.inv', Matrix.mul_one, ofM_toM]
  rw [key, key, e2] at h1
  have h2 : ‖X - ofM (B * S)‖ ^ 2 ≤ ‖X - y‖ ^ 2 := le_of_mul_le_mul_left (by linarith) hn'
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

end whit

/-! ### The expected error of the ERM -/

/-- Given the inputs, the expected error of the ERM is the conditional risk. -/
lemma lintegral_erm (hn : 0 < n) {z : Fin n → EuclideanSpace ℝ (Fin p)}
    (hr : Root (gramOf z) (CFC.sqrt (gramOf z)) (emb p d)) {t : Vec m p → Vec m p}
    (ht : ∀ x, IsBest (lowRank d) x (t x)) (T : Matrix (Fin m) (Fin p) ℝ) {σ : ℝ} (hσ : 0 < σ)
    {B : Vec m n → Matrix (Fin m) (Fin p) ℝ} (hB : ∀ e, IsERM d z (targets T σ z e) (B e)) :
    ∫⁻ e, ENNReal.ofReal (frobSq (B e - T)) ∂(stdGaussian (Vec m n))
      = condRisk t T (gramOf z) (σ ^ 2 / n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hv : 0 < σ ^ 2 / (n : ℝ) := by positivity
  have hs : √(σ ^ 2 / (n : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  have hW := whit_orth hn hr
  set S := CFC.sqrt (gramOf z) with hS
  have hmap : (stdGaussian (Vec m n)).map (lr (1 : Matrix (Fin m) (Fin m) ℝ) (whit z))
      = stdGaussian (Vec m p) := by
    refine map_coisometry _ fun x => ?_
    rw [adjoint_lr, Matrix.transpose_one]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_eq, norm_sq_eq, toM_lr, Matrix.one_mul, frobSq_mul_frame hW]
  have hd := ae_differentiable_shift d (ofM (T * S)) hs
  -- on the differentiable points the truncation is the gradient, which is measurable
  set f : Vec m p → ENNReal := fun g => ENNReal.ofReal
    (‖lr (1 : Matrix (Fin m) (Fin m) ℝ) S⁻¹
      (grad (lowRank d) (ofM (T * S) + √(σ ^ 2 / n) • g) - ofM (T * S))‖ ^ 2) with hf
  have hfm : Measurable f := by
    have h1 : Measurable fun g : Vec m p => grad (lowRank d) (ofM (T * S) + √(σ ^ 2 / n) • g) :=
      (measurable_grad _).comp (by fun_prop)
    exact (((ContinuousLinearMap.continuous _).measurable.comp
      (h1.sub_const _)).norm.pow_const 2).ennreal_ofReal
  have e1 : condRisk t T (gramOf z) (σ ^ 2 / n) = ∫⁻ g, f g ∂(stdGaussian (Vec m p)) := by
    unfold condRisk
    refine lintegral_congr_ae ?_
    filter_upwards [hd] with g hg
    simp only [hf]
    rw [(ht _).grad_eq hg]
  rw [e1, ← hmap, lintegral_map hfm (ContinuousLinearMap.continuous _).measurable]
  have hd' : ∀ᵐ e ∂(stdGaussian (Vec m n)), DifferentiableAt ℝ (pot (lowRank d))
      (ofM (T * S) + √(σ ^ 2 / n) • lr (1 : Matrix (Fin m) (Fin m) ℝ) (whit z) e) := by
    rw [← hmap] at hd
    exact ae_of_ae_map (ContinuousLinearMap.continuous _).measurable.aemeasurable hd
  refine lintegral_congr_ae ?_
  filter_upwards [hd'] with e he
  simp only [hf]
  rw [((hB e).isBest hn hr hσ.le).grad_eq he]
  congr 1
  rw [norm_sq_eq, toM_lr, Matrix.one_mul, toM_sub, toM_ofM, toM_ofM, ← Matrix.sub_mul,
    Matrix.mul_assoc, hr.inv, Matrix.mul_one]

/-- **The representation of `r_n(T)`** (first display of Appendix C.10): the expected squared error
of the ERM is `expRisk t T n (σ² / n)`. -/
theorem erm_risk {C₁ C₂ : ℝ} {n₀ : ℕ} (hG : GramMoments p d C₁ C₂ n₀) (hdp : d ≤ p) (hn : n₀ ≤ n)
    {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x)) (T : Matrix (Fin m) (Fin p) ℝ)
    {σ : ℝ} (hσ : 0 < σ)
    {B : (Fin n → EuclideanSpace ℝ (Fin p)) → Vec m n → Matrix (Fin m) (Fin p) ℝ}
    (hB : ∀ z e, IsERM d z (targets T σ z e) (B z e)) :
    ∫⁻ z, ∫⁻ e, ENNReal.ofReal (frobSq (B z e - T)) ∂(stdGaussian (Vec m n)) ∂(rows n p)
      = expRisk t T n (σ ^ 2 / n) := by
  have hn0 : 0 < n := by have := hG.pos; omega
  refine lintegral_congr_ae ?_
  filter_upwards [ae_root hG hdp hn] with z hz
  exact lintegral_erm hn0 hz ht T hσ (hB z)

/-! ### The population risk -/

lemma integral_noise (a : Fin m → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ e : EuclideanSpace ℝ (Fin m), ∑ i, (a i + σ * e i) ^ 2 ∂(stdGaussian _)
      = ∑ i, a i ^ 2 + m * σ ^ 2 := by
  have h : ∀ i, Integrable (fun e : EuclideanSpace ℝ (Fin m) => (a i + σ * e i) ^ 2)
      (stdGaussian _) ∧ ∫ e : EuclideanSpace ℝ (Fin m), (a i + σ * e i) ^ 2 ∂(stdGaussian _)
        = a i ^ 2 + σ ^ 2 := by
    intro i
    set u : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i σ with hu
    have e1 : ∀ e : EuclideanSpace ℝ (Fin m), ⟪u, e⟫ = σ * e i := fun e => by
      rw [hu, EuclideanSpace.inner_single_left]; simp
    have e2 : ‖u‖ ^ 2 = σ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, e1, hu]; simp [sq]
    set c : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (σ⁻¹ * a i) with hc
    have e3 : ⟪u, c⟫ = a i := by
      rw [e1, hc]; simp [mul_inv_cancel_left₀ hσ.ne']
    have h1 := integral_inner_add_sq u c
    simp only [inner_add_right, e3] at h1
    simp only [e1, e2] at h1
    refine ⟨?_, h1⟩
    have h2 : MemLp (fun e : EuclideanSpace ℝ (Fin m) => a i + ⟪u, e⟫) 2 (stdGaussian _) :=
      (memLp_const _).add (memLp_inner u)
    simpa only [e1] using h2.integrable_sq
  rw [integral_finsetSum _ fun i _ => (h i).1, Finset.sum_congr rfl fun i _ => (h i).2,
    Finset.sum_add_distrib]
  simp

/-- `K R_K(B) = E ‖(T - B) Z + σ e‖² = ‖B - T‖_F² + m σ²`. -/
theorem population_risk (T B : Matrix (Fin m) (Fin p) ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ z : EuclideanSpace ℝ (Fin p), ∫ e : EuclideanSpace ℝ (Fin m),
        ∑ i, (((T - B) *ᵥ z.ofLp) i + σ * e i) ^ 2 ∂(stdGaussian _) ∂(stdGaussian _)
      = frobSq (B - T) + m * σ ^ 2 := by
  simp only [integral_noise _ hσ]
  have h : ∀ i, Integrable (fun z : EuclideanSpace ℝ (Fin p) => ((T - B) *ᵥ z.ofLp) i ^ 2)
      (stdGaussian _) ∧ ∫ z : EuclideanSpace ℝ (Fin p), ((T - B) *ᵥ z.ofLp) i ^ 2 ∂(stdGaussian _)
        = ∑ j, (T - B) i j ^ 2 := by
    intro i
    set u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 ((T - B) i) with hu
    have e1 : ∀ z : EuclideanSpace ℝ (Fin p), ((T - B) *ᵥ z.ofLp) i = ⟪u, z⟫ := fun z => by
      rw [PiLp.inner_apply]
      simp [hu, Matrix.mulVec, dotProduct, mul_comm]
    simp only [e1]
    refine ⟨(memLp_inner u).integrable_sq, ?_⟩
    rw [integral_inner_sq, EuclideanSpace.real_norm_sq_eq]
  rw [integral_add (integrable_finsetSum _ fun i _ => (h i).1) (integrable_const _),
    integral_finsetSum _ fun i _ => (h i).1, Finset.sum_congr rfl fun i _ => (h i).2]
  have e : frobSq (B - T) = ∑ i, ∑ j, (T - B) i j ^ 2 := by
    rw [← frobSq_neg, neg_sub]; rfl
  rw [e]; simp

end JepaIsotropy
