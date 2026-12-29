import JepaIsotropy.WeightedLoss
import JepaIsotropy.NoiseScale

/-!
# Gaussian averages of matrix polynomials (Lemma C.1, Part 2)

Homogeneous polynomials are integrable, the odd ones have mean zero, `E tr(X G Y Gᵀ) = tr X tr Y`,
and disjoint blocks `P₁ G Q₁`, `P₂ G Q₂` are averaged one after the other.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

section homog

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `f` is continuous and homogeneous of degree `k`. -/
structure w_Homog (k : ℕ) (f : E → ℝ) : Prop where
  cont : Continuous f
  hom : ∀ (c : ℝ) x, f (c • x) = c ^ k * f x

omit [MeasurableSpace E] [BorelSpace E] in
lemma w_Homog.bound {k : ℕ} {f : E → ℝ} (h : w_Homog k f) : ∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C * ‖x‖ ^ k := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn h.cont.continuousOn
  have h0 : ‖f 0‖ ≤ C := hC 0 (by simp)
  refine ⟨C, (norm_nonneg _).trans h0, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · have h1 := h.hom 0 0
    rw [smul_zero] at h1
    rw [h1, abs_mul, norm_zero, mul_comm]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 0 ^ k)]
    exact mul_le_mul_of_nonneg_right h0 (by positivity)
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have e : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    have h1 : ‖f (‖x‖⁻¹ • x)‖ ≤ C := hC _ (by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
    nth_rewrite 1 [e]
    rw [h.hom, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ k), mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)

lemma integrable_norm_pow' (k : ℕ) : Integrable (fun x : E => ‖x‖ ^ k) (stdGaussian E) :=
  (IsGaussian.memLp_id (stdGaussian E) k (by simp)).integrable_norm_pow'

lemma w_Homog.integrable {k : ℕ} {f : E → ℝ} (h : w_Homog k f) : Integrable f (stdGaussian E) := by
  obtain ⟨C, -, hC⟩ := h.bound
  exact Integrable.mono' ((integrable_norm_pow' k).const_mul C) h.cont.aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

lemma w_Homog.integral_odd {k : ℕ} {f : E → ℝ} (h : w_Homog k f) (hk : Odd k) :
    ∫ x, f x ∂(stdGaussian E) = 0 := by
  have h1 := integral_neg_stdGaussian h.cont.measurable
  have h2 : ∀ x, f (-x) = -f x := fun x => by
    have := h.hom (-1) x
    rw [neg_one_smul, hk.neg_one_pow, neg_one_mul] at this
    exact this
  simp only [h2, integral_neg] at h1
  linarith

omit [BorelSpace E] in
lemma w_Homog.integral_smul {k : ℕ} {f : E → ℝ} (h : w_Homog k f) (c : ℝ) :
    ∫ x, f (c • x) ∂(stdGaussian E) = c ^ k * ∫ x, f x ∂(stdGaussian E) := by
  simp only [h.hom, integral_const_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma w_Homog.add {k : ℕ} {f g : E → ℝ} (h : w_Homog k f) (h' : w_Homog k g) :
    w_Homog k fun x => f x + g x :=
  ⟨h.cont.add h'.cont, fun c x => by rw [h.hom, h'.hom]; ring⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma w_Homog.const_mul {k : ℕ} {f : E → ℝ} (h : w_Homog k f) (a : ℝ) :
    w_Homog k fun x => a * f x :=
  ⟨h.cont.const_mul a, fun c x => by rw [h.hom]; ring⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma w_Homog.comp {k : ℕ} {f : E → ℝ} (h : w_Homog k f) (L : E →L[ℝ] E) :
    w_Homog k fun x => f (L x) :=
  ⟨h.cont.comp L.continuous, fun c x => by rw [map_smul, h.hom]⟩

/-- A linear map with `‖L† t‖ = ‖t‖` does not change a Gaussian average. -/
lemma integral_comp_isometry (L : E →L[ℝ] E) (hL : ∀ t, ‖ContinuousLinearMap.adjoint L t‖ = ‖t‖)
    {f : E → ℝ} (hf : Measurable f) :
    ∫ x, f (L x) ∂(stdGaussian E) = ∫ x, f x ∂(stdGaussian E) := by
  have h := integral_map (μ := stdGaussian E) L.continuous.measurable.aemeasurable
    hf.aestronglyMeasurable
  rw [map_coisometry L hL] at h
  exact h.symm

/-- If `f x + f (L x) = 2 g x` for such an `L`, then `f` and `g` have the same average. -/
lemma integral_flip (L : E →L[ℝ] E) (hL : ∀ t, ‖ContinuousLinearMap.adjoint L t‖ = ‖t‖) {k : ℕ}
    {f g : E → ℝ} (hf : w_Homog k f) (h : ∀ x, f x + f (L x) = 2 * g x) :
    ∫ x, f x ∂(stdGaussian E) = ∫ x, g x ∂(stdGaussian E) := by
  have h1 := integral_comp_isometry L hL hf.cont.measurable
  have h2 := integral_add hf.integrable (hf.comp L).integrable
  simp only [h, integral_const_mul] at h2
  linarith

end homog

variable {m p : ℕ}

/-! ### Blocks -/

lemma continuous_toM : Continuous (toM : Vec m p → Matrix (Fin m) (Fin p) ℝ) :=
  continuous_matrix fun i j => (EuclideanSpace.proj (𝕜 := ℝ) (i, j)).continuous

lemma lr_symm {P : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ} (hP : IsProj P)
    (hQ : IsProj Q) : ContinuousLinearMap.adjoint (lr P Q) = lr P Q := by
  rw [adjoint_lr, hP.symm, hQ.symm]

lemma lr_lr {P P' : Matrix (Fin m) (Fin m) ℝ} {Q Q' : Matrix (Fin p) (Fin p) ℝ} (x : Vec m p) :
    lr P Q (lr P' Q' x) = lr (P * P') (Q' * Q) x := by
  have : toM (lr P Q (lr P' Q' x)) = toM (lr (P * P') (Q' * Q) x) := by
    simp only [toM_lr, Matrix.mul_assoc]
  simpa using congrArg ofM this

lemma lr_split {P : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ} (hP : IsProj P)
    (hQ : IsProj Q) (x : Vec m p) :
    ⟪lr P Q x, lr P Q x⟫ = ⟪lr P Q x, x⟫ := by
  nth_rewrite 2 [← lr_symm hP hQ]
  rw [ContinuousLinearMap.adjoint_inner_right, lr_lr, hP.idem, hQ.idem]

/-- The sign change of the block `P G Q`. -/
noncomputable def sgn (P : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) :
    Vec m p →L[ℝ] Vec m p := ContinuousLinearMap.id ℝ _ - (2 : ℝ) • lr P Q

lemma norm_sgn {P : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ} (hP : IsProj P)
    (hQ : IsProj Q) (t : Vec m p) : ‖ContinuousLinearMap.adjoint (sgn P Q) t‖ = ‖t‖ := by
  have e : ContinuousLinearMap.adjoint (sgn P Q) = sgn P Q := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    simp only [sgn, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
    nth_rewrite 1 [← lr_symm hP hQ]
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [e]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp only [sgn, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply]
  rw [@norm_sub_sq_real, norm_smul, inner_smul_right, mul_pow,
    ← real_inner_self_eq_norm_sq (lr P Q t), lr_split hP hQ, real_inner_comm]
  norm_num
  ring

lemma toM_sgn (P : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) (x : Vec m p) :
    toM (sgn P Q x) = toM x - (2 : ℝ) • (P * toM x * Q) := rfl

/-- Disjoint blocks are independent. -/
theorem integral_blocks {P1 P2 : Matrix (Fin m) (Fin m) ℝ} {Q1 Q2 : Matrix (Fin p) (Fin p) ℝ}
    (hP : IsProj P1) (hQ : IsProj Q1) (h21 : P2 * P1 = 0 ∨ Q1 * Q2 = 0)
    {f : Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ → ℝ} {k : ℕ}
    (hf : w_Homog k fun x : Vec m p => f (P1 * toM x * Q1) (P2 * toM x * Q2)) :
    ∫ x : Vec m p, f (P1 * toM x * Q1) (P2 * toM x * Q2) ∂(stdGaussian _)
      = ∫ x : Vec m p, ∫ y : Vec m p, f (P1 * toM x * Q1) (P2 * toM y * Q2)
          ∂(stdGaussian _) ∂(stdGaussian _) := by
  set A : Vec m p →L[ℝ] Vec m p := lr P1 Q1 with hA
  set B : Vec m p →L[ℝ] Vec m p := ContinuousLinearMap.id ℝ _ - A with hB
  have eA : ContinuousLinearMap.adjoint A = A := lr_symm hP hQ
  have eB : ContinuousLinearMap.adjoint B = B := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    simp only [hB, _root_.sub_apply, ContinuousLinearMap.id_apply, inner_sub_left, inner_sub_right]
    nth_rewrite 1 [← eA]
    rw [ContinuousLinearMap.adjoint_inner_left]
  have h1 := (integral_split A B (fun t => by
    rw [eA, eB, hB]
    simp only [_root_.sub_apply, ContinuousLinearMap.id_apply]
    rw [@norm_sub_sq_real, real_inner_comm, ← lr_split hP hQ, real_inner_self_eq_norm_sq]
    ring) hf.cont.measurable hf.integrable).1
  rw [h1]
  have key : ∀ x y : Vec m p, P1 * toM (A x + B y) * Q1 = P1 * toM x * Q1 ∧
      P2 * toM (A x + B y) * Q2 = P2 * toM y * Q2 := by
    intro x y
    have e1 : toM (A x + B y) = P1 * toM x * Q1 + (toM y - P1 * toM y * Q1) := rfl
    have e2 : ∀ Z : Matrix (Fin m) (Fin p) ℝ, P1 * (P1 * Z * Q1) * Q1 = P1 * Z * Q1 := by
      intro Z
      rw [Matrix.mul_assoc P1 Z, ← Matrix.mul_assoc P1 P1, hP.idem, Matrix.mul_assoc P1,
        Matrix.mul_assoc Z, hQ.idem]
    have e3 : ∀ Z : Matrix (Fin m) (Fin p) ℝ, P2 * (P1 * Z * Q1) * Q2 = 0 := by
      intro Z
      rcases h21 with h | h
      · rw [Matrix.mul_assoc P1 Z, ← Matrix.mul_assoc P2 P1, h, Matrix.zero_mul, Matrix.zero_mul]
      · rw [Matrix.mul_assoc P2, Matrix.mul_assoc _ Q1, h, Matrix.mul_zero, Matrix.mul_zero]
    rw [e1]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, e2, e3]
    exact ⟨by abel, by abel⟩
  simp only [(key _ _).1, (key _ _).2]

/-! ### Second moments -/

lemma inner_ofM (A : Matrix (Fin m) (Fin p) ℝ) (x : Vec m p) :
    ⟪ofM A, x⟫ = ∑ i, ∑ j, A i j * x (i, j) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [mul_comm]

lemma integral_coord_coord (q q' : Fin m × Fin p) :
    ∫ x : Vec m p, x q * x q' ∂(stdGaussian _) = if q = q' then 1 else 0 := by
  have h : ∀ u w : Vec m p, ∫ x : Vec m p, ⟪u, x⟫ * ⟪w, x⟫ ∂(stdGaussian _) = ⟪u, w⟫ := by
    intro u w
    have e : ∀ x : Vec m p, ⟪u, x⟫ * ⟪w, x⟫ = 1 / 4 * (⟪u + w, x⟫ ^ 2 - ⟪u - w, x⟫ ^ 2) := by
      intro x; rw [inner_add_left, inner_sub_left]; ring
    simp only [e]
    rw [integral_const_mul, integral_sub (memLp_inner _).integrable_sq
      (memLp_inner _).integrable_sq, integral_inner_sq, integral_inner_sq, @norm_add_sq_real,
      @norm_sub_sq_real]
    ring
  have h1 := h (EuclideanSpace.single q 1) (EuclideanSpace.single q' 1)
  simp only [EuclideanSpace.inner_single_left] at h1
  simpa [PiLp.single_apply, eq_comm] using h1

lemma integrable_coord_coord (q q' : Fin m × Fin p) :
    Integrable (fun x : Vec m p => x q * x q') (stdGaussian _) :=
  w_Homog.integrable (k := 2) ⟨by fun_prop, fun c x => by simp only [PiLp.smul_apply, smul_eq_mul]; ring⟩

/-- `E tr(X G Y Gᵀ) = tr X tr Y`. -/
theorem integral_trace (X : Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin p) (Fin p) ℝ) :
    ∫ x : Vec m p, (X * toM x * Y * (toM x)ᵀ).trace ∂(stdGaussian _) = X.trace * Y.trace := by
  have e : ∀ x : Vec m p, (X * toM x * Y * (toM x)ᵀ).trace
      = ∑ i, ∑ l, ∑ j, ∑ k, X i k * Y j l * (x (k, j) * x (i, l)) := by
    intro x
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, toM_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hi : ∀ i l j k, Integrable (fun x : Vec m p => X i k * Y j l * (x (k, j) * x (i, l)))
      (stdGaussian _) := fun i l j k => (integrable_coord_coord _ _).const_mul _
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ =>
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi i l j k]
  have e2 : ∀ i, ∫ x : Vec m p, ∑ l, ∑ j, ∑ k, X i k * Y j l * (x (k, j) * x (i, l))
      ∂(stdGaussian _) = X i i * Y.trace := by
    intro i
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => hi i l j k, Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi i l j k]
    simp only [integral_finsetSum _ fun k _ => hi i l _ k, integral_const_mul,
      integral_coord_coord, Prod.mk.injEq]
    rw [Finset.sum_eq_single l, Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  simp only [e2, ← Finset.sum_mul]
  rfl

/-- `E tr(X (P G Q) Y (P G Q)ᵀ) = tr(X P) tr(Y Q)`. -/
theorem integral_trace_block {P : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hP : IsProj P) (hQ : IsProj Q) (X : Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin p) (Fin p) ℝ) :
    ∫ x : Vec m p, (X * (P * toM x * Q) * Y * (P * toM x * Q)ᵀ).trace ∂(stdGaussian _)
      = (X * P).trace * (Y * Q).trace := by
  have e : ∀ x : Vec m p, (X * (P * toM x * Q) * Y * (P * toM x * Q)ᵀ).trace
      = ((P * X * P) * toM x * (Q * Y * Q) * (toM x)ᵀ).trace := by
    intro x
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hP.symm, hQ.symm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [e]
  rw [integral_trace, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP.idem, Matrix.trace_mul_comm,
    Matrix.trace_mul_comm (Q * Y), ← Matrix.mul_assoc, hQ.idem, Matrix.trace_mul_comm Q]

/-- `E tr(Y (P G Q)ᵀ X (P G Q)) = tr(X P) tr(Y Q)`. -/
theorem integral_trace_block' {P : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hP : IsProj P) (hQ : IsProj Q) (X : Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin p) (Fin p) ℝ) :
    ∫ x : Vec m p, (Y * (P * toM x * Q)ᵀ * X * (P * toM x * Q)).trace ∂(stdGaussian _)
      = (X * P).trace * (Y * Q).trace := by
  rw [← integral_trace_block hP hQ X Y]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

end JepaIsotropy
