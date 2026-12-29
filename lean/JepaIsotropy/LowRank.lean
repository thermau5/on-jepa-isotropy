import JepaIsotropy.Structure
import JepaIsotropy.GaussianTools

/-!
# Gaussian matrices and the distance to the low-rank matrices

A matrix in `ℝ^{m×p}` is a vector of the Euclidean space `Vec m p`.  `lowRank r` is the set of
matrices of rank at most `r`, so the squared distance to it is the discarded energy
`‖X - [X]_r‖_F²`.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-- `m × p` matrices with the Frobenius inner product. -/
abbrev Vec (m p : ℕ) := EuclideanSpace ℝ (Fin m × Fin p)

section algebra

variable {m p m' p' : ℕ}

def toM (x : Vec m p) : Matrix (Fin m) (Fin p) ℝ := Matrix.of fun i j => x (i, j)

def ofM (A : Matrix (Fin m) (Fin p) ℝ) : Vec m p := WithLp.toLp 2 fun q => A q.1 q.2

@[simp] lemma toM_ofM (A : Matrix (Fin m) (Fin p) ℝ) : toM (ofM A) = A := rfl
@[simp] lemma ofM_toM (x : Vec m p) : ofM (toM x) = x := rfl
@[simp] lemma toM_apply (x : Vec m p) (i : Fin m) (j : Fin p) : toM x i j = x (i, j) := rfl
@[simp] lemma ofM_apply (A : Matrix (Fin m) (Fin p) ℝ) (q : Fin m × Fin p) :
    ofM A q = A q.1 q.2 := rfl
lemma toM_add (x y : Vec m p) : toM (x + y) = toM x + toM y := rfl
lemma toM_sub (x y : Vec m p) : toM (x - y) = toM x - toM y := rfl
lemma toM_neg (x : Vec m p) : toM (-x) = -toM x := rfl
lemma toM_smul (c : ℝ) (x : Vec m p) : toM (c • x) = c • toM x := rfl

lemma norm_sq_eq (x : Vec m p) : ‖x‖ ^ 2 = frobSq (toM x) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  rfl

lemma inner_eq (x y : Vec m p) : ⟪x, y⟫ = ((toM x)ᵀ * toM y).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, toM_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [mul_comm]

/-- `X ↦ P X Q`. -/
noncomputable def lr (P : Matrix (Fin m') (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p') ℝ) :
    Vec m p →L[ℝ] Vec m' p' :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ofM (P * toM x * Q)
      map_add' := fun x y => by
        rw [toM_add, Matrix.mul_add, Matrix.add_mul]; rfl
      map_smul' := fun c x => by
        rw [toM_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl }

lemma toM_lr (P : Matrix (Fin m') (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p') ℝ) (x : Vec m p) :
    toM (lr P Q x) = P * toM x * Q := rfl

lemma adjoint_lr (P : Matrix (Fin m') (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p') ℝ) :
    ContinuousLinearMap.adjoint (lr P Q) = lr Pᵀ Qᵀ := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [inner_eq, inner_eq, toM_lr, toM_lr]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `X ↦ P X`. -/
noncomputable def lmul (P : Matrix (Fin m') (Fin m) ℝ) : Vec m p →L[ℝ] Vec m' p :=
  lr P (1 : Matrix (Fin p) (Fin p) ℝ)

lemma toM_lmul (P : Matrix (Fin m') (Fin m) ℝ) (x : Vec m p) : toM (lmul P x) = P * toM x := by
  rw [lmul, toM_lr, Matrix.mul_one]

lemma adjoint_lmul (P : Matrix (Fin m') (Fin m) ℝ) :
    ContinuousLinearMap.adjoint (lmul P : Vec m p →L[ℝ] Vec m' p) = lmul Pᵀ := by
  rw [lmul, adjoint_lr, Matrix.transpose_one, lmul]

/-! ### Low rank -/

def lowRank (r : ℕ) : Set (Vec m p) := {x | (toM x).rank ≤ r}

lemma lowRank_smul {r : ℕ} (c : ℝ) (y : Vec m p) (hy : y ∈ lowRank r) : c • y ∈ lowRank r := by
  have h : toM (c • y) = (c • (1 : Matrix (Fin m) (Fin m) ℝ)) * toM y := by
    rw [toM_smul, Matrix.smul_mul, Matrix.one_mul]
  change (toM (c • y)).rank ≤ r
  rw [h]
  exact (Matrix.rank_mul_le_right _ _).trans hy

/-- The truncated singular value decomposition is a best approximation (Eckart-Young). -/
lemma isBest_trunc (x : Vec m p) {V : Matrix (Fin p) (Fin p) ℝ} (hV : IsRightSVD (toM x) V)
    (r : ℕ) : IsBest (lowRank r) x (ofM (trunc (toM x) V r)) := by
  refine ⟨rank_trunc_le _ _ _, fun z hz => ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sub_rev, norm_sub_rev x z, norm_sq_eq, norm_sq_eq, toM_sub, toM_sub, toM_ofM,
    eckartYoung_eq hV]
  exact eckartYoung_le hz

lemma exists_best (r : ℕ) (x : Vec m p) : ∃ y, IsBest (lowRank r) x y := by
  obtain ⟨V, hV⟩ := exists_isRightSVD (toM x)
  exact ⟨_, isBest_trunc x hV r⟩

lemma lowRank_nonempty (r : ℕ) : (lowRank r : Set (Vec m p)).Nonempty :=
  let ⟨y, hy⟩ := exists_best (m := m) (p := p) r 0
  ⟨y, hy.1⟩

/-- A matrix of rank at most `r` is fixed by a projection of rank at most `r` on the left. -/
lemma exists_proj_left {r : ℕ} {A : Matrix (Fin m) (Fin p) ℝ} (hA : A.rank ≤ r) :
    ∃ P, IsProj P ∧ P * A = A ∧ P.rank ≤ r := by
  obtain ⟨V, hV⟩ := exists_isRightSVD Aᵀ
  have hP := topProj_isProj hV.orth r
  refine ⟨topProj V r, hP, ?_, rank_topProj_le V r⟩
  have h := congrArg Matrix.transpose
    (mul_topProj_of_rank_le hV (r := r) (by rwa [Matrix.rank_transpose]))
  rwa [Matrix.transpose_mul, hP.symm, Matrix.transpose_transpose] at h

/-- Every best approximation is a projection of `X` on the left. -/
lemma IsBest.exists_proj {r : ℕ} {x y : Vec m p} (h : IsBest (lowRank r) x y) :
    ∃ P, IsProj P ∧ y = lmul P x := by
  obtain ⟨P, hP, hPy, hPr⟩ := exists_proj_left h.1
  refine ⟨P, hP, ?_⟩
  have hmem : lmul P x ∈ lowRank r := by
    change (toM (lmul P x)).rank ≤ r
    rw [toM_lmul]
    exact (Matrix.rank_mul_le_left _ _).trans hPr
  have hle := h.2 _ hmem
  have hPy' : lmul P y = y := by
    have : toM (lmul P y) = toM y := by exact (toM_lmul P y).trans hPy
    simpa using congrArg ofM this
  have horth : ⟪x - lmul P x, lmul P x - y⟫ = 0 := by
    have e : lmul P x - y = lmul P (x - y) := by rw [map_sub, hPy']
    have hadj : ContinuousLinearMap.adjoint (lmul P : Vec m p →L[ℝ] Vec m p) = lmul P := by
      rw [adjoint_lmul, hP.symm]
    have hidem : ∀ z : Vec m p, lmul P (lmul P z) = lmul P z := by
      intro z
      have : toM (lmul P (lmul P z)) = toM (lmul P z) := by
        rw [toM_lmul, toM_lmul, ← Matrix.mul_assoc, hP.idem]
      simpa using congrArg ofM this
    rw [e, ← ContinuousLinearMap.adjoint_inner_left, hadj, map_sub, hidem, sub_self,
      inner_zero_left]
  have hpyth : ‖x - y‖ ^ 2 = ‖x - lmul P x‖ ^ 2 + ‖lmul P x - y‖ ^ 2 := by
    have : x - y = (x - lmul P x) + (lmul P x - y) := by abel
    rw [this, @norm_add_sq_real, horth]
    ring
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have h2 : ‖lmul P x - y‖ ^ 2 ≤ 0 := by linarith
  have h3 : ‖lmul P x - y‖ = 0 := by
    have := sq_nonneg ‖lmul P x - y‖
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 this)
  exact (sub_eq_zero.1 (norm_eq_zero.1 h3)).symm

/-- An orthogonal matrix on the left. -/
lemma norm_lmul_orth {O : Matrix (Fin m) (Fin m) ℝ} (hO : Oᵀ * O = 1) (x : Vec m p) :
    ‖lmul O x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq, norm_sq_eq, toM_lmul, frobSq_eq_trace, frobSq_eq_trace,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, hO, Matrix.one_mul]

lemma IsBest.orthogonal {r : ℕ} {x y : Vec m p} (h : IsBest (lowRank r) x y)
    {O : Matrix (Fin m) (Fin m) ℝ} (hO : Oᵀ * O = 1) :
    IsBest (lowRank r) (lmul O x) (lmul O y) := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.1 hO
  refine ⟨?_, fun z hz => ?_⟩
  · change (toM (lmul O y)).rank ≤ r
    rw [toM_lmul]
    exact (Matrix.rank_mul_le_right _ _).trans h.1
  · have hz' : lmul Oᵀ z ∈ lowRank r := by
      change (toM (lmul Oᵀ z)).rank ≤ r
      rw [toM_lmul]
      exact (Matrix.rank_mul_le_right _ _).trans hz
    have e : z = lmul O (lmul Oᵀ z) := by
      have : toM (lmul O (lmul Oᵀ z)) = toM z := by
        rw [toM_lmul, toM_lmul, ← Matrix.mul_assoc, hO',
          Matrix.one_mul]
      simpa using (congrArg ofM this).symm
    rw [e, ← map_sub, ← map_sub, norm_lmul_orth hO, norm_lmul_orth hO]
    exact h.2 _ hz'

/-! ### Frames adapted to a matrix -/

/-- The right singular vectors of `A`, split after the first `c`. -/
structure Frame {c k n : ℕ} (A : Matrix (Fin n) (Fin (c + k)) ℝ)
    (S : Matrix (Fin (c + k)) (Fin c) ℝ) (W : Matrix (Fin (c + k)) (Fin k) ℝ) : Prop where
  orth : Wᵀ * W = 1
  orth_left : Sᵀ * S = 1
  cross : Wᵀ * S = 0
  complete : S * Sᵀ + W * Wᵀ = 1
  gram : (A * W)ᵀ * (A * W) = Matrix.diagonal fun j : Fin k => lam A (c + j)

lemma exists_frame {c k n : ℕ} (A : Matrix (Fin n) (Fin (c + k)) ℝ) :
    ∃ S W, Frame A S W := by
  obtain ⟨V, hV⟩ := exists_isRightSVD A
  have hO : ∀ i j, ∑ l, V l i * V l j = if i = j then 1 else 0 := fun i j => by
    have := congrFun (congrFun hV.orth i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  refine ⟨V.submatrix id (Fin.castAdd k), V.submatrix id (Fin.natAdd c), ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id, hO,
      Matrix.one_apply, Fin.natAdd_inj]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id, hO,
      Matrix.one_apply, Fin.castAdd_inj]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id, hO,
      Matrix.zero_apply]
    rw [ite_eq_right]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · ext i j
    have := congrFun (congrFun hV.orth' i) j
    rw [Matrix.mul_apply, Fin.sum_univ_add] at this
    simpa [Matrix.add_apply, Matrix.mul_apply] using this
  · have h1 : Vᵀ * JepaIsotropy.gram A * V = Matrix.diagonal fun i : Fin (c + k) => lam A i := by
      rw [hV.spec]
      simp only [Matrix.mul_assoc]
      rw [hV.orth, Matrix.mul_one, ← Matrix.mul_assoc, hV.orth, Matrix.one_mul]
    have h2 : A * V.submatrix id (Fin.natAdd c) = (A * V).submatrix id (Fin.natAdd c) := by
      ext i j; simp [Matrix.mul_apply]
    have h3 : (A * V)ᵀ * (A * V) = Vᵀ * JepaIsotropy.gram A * V := by
      rw [JepaIsotropy.gram, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    ext i j
    have h4 := congrFun (congrFun (h3.trans h1) (Fin.natAdd c i)) (Fin.natAdd c j)
    rw [h2]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id] at h4 ⊢
    rw [h4]
    simp [Matrix.diagonal_apply]

end algebra

/-! ### Gaussian matrices -/

section gaussian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The image of a standard Gaussian under `L` with `‖L† t‖ = ‖t‖` is standard Gaussian. -/
theorem map_coisometry (L : E →L[ℝ] F) (h : ∀ t, ‖ContinuousLinearMap.adjoint L t‖ = ‖t‖) :
    (stdGaussian E).map L = stdGaussian F := by
  have : IsProbabilityMeasure ((stdGaussian E).map L) :=
    ⟨by rw [Measure.map_apply L.continuous.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_apply, integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
  simp only [← ContinuousLinearMap.adjoint_inner_right]
  rw [← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, h]

lemma integrable_norm_sq : Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable_norm_pow two_ne_zero

lemma integrable_of_quadratic {f : E → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ x, |f x| ≤ C * (‖x‖ ^ 2 + 1)) : Integrable f (stdGaussian E) := by
  refine Integrable.mono' ((integrable_norm_sq.add (integrable_const 1)).const_mul C)
    hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  simpa using h x

lemma integral_inner_add_sq (u a : E) :
    ∫ x, ⟪u, a + x⟫ ^ 2 ∂(stdGaussian E) = ⟪u, a⟫ ^ 2 + ‖u‖ ^ 2 := by
  have h1 : Integrable (fun x : E => ⟪u, x⟫) (stdGaussian E) :=
    (memLp_inner u).integrable one_le_two
  have h2 : Integrable (fun x : E => ⟪u, x⟫ ^ 2) (stdGaussian E) := (memLp_inner u).integrable_sq
  have h3 : ∫ x, ⟪u, x⟫ ∂(stdGaussian E) = 0 := integral_strongDual_stdGaussian (innerSL ℝ u)
  have e : ∀ x : E, ⟪u, a + x⟫ ^ 2 = ⟪u, a⟫ ^ 2 + (2 * ⟪u, a⟫ * ⟪u, x⟫ + ⟪u, x⟫ ^ 2) := by
    intro x; rw [inner_add_right]; ring
  simp only [e]
  have h4 : Integrable (fun x : E => 2 * ⟪u, a⟫ * ⟪u, x⟫) (stdGaussian E) := h1.const_mul _
  have h5 : Integrable (fun x : E => 2 * ⟪u, a⟫ * ⟪u, x⟫ + ⟪u, x⟫ ^ 2) (stdGaussian E) := h4.add h2
  rw [integral_add (integrable_const _) h5, integral_add h4 h2, integral_const_mul, h3,
    integral_inner_sq]
  simp

/-- `E f(a + G) = E f(G) exp(⟨a, G⟩ - ‖a‖² / 2)`. -/
theorem integral_shift (a : E) {f : E → ℝ} (hf : Measurable f) :
    ∫ x, f (a + x) ∂(stdGaussian E) = ∫ x, tilt a x * f x ∂(stdGaussian E) := by
  have hm : Measurable fun x : E => a + x := by fun_prop
  rw [← integral_map hm.aemeasurable (f := f) hf.aestronglyMeasurable, map_shift,
    integral_withDensity_eq_integral_toReal_smul (measurable_tilt a).ennreal_ofReal (by simp)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (tilt_pos a x).le, smul_eq_mul]

lemma integrable_shift (a : E) {f : E → ℝ} (hf : Measurable f)
    (h : Integrable (fun x => f (a + x)) (stdGaussian E)) :
    Integrable (fun x => tilt a x * f x) (stdGaussian E) := by
  have hm : Measurable fun x : E => a + x := by fun_prop
  have h1 : Integrable f ((stdGaussian E).map fun x => a + x) :=
    (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).2 h
  rw [map_shift, integrable_withDensity_iff_integrable_smul' (measurable_tilt a).ennreal_ofReal
    (by simp)] at h1
  refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (tilt_pos a x).le, smul_eq_mul]

lemma integral_neg_stdGaussian {f : E → ℝ} (hf : Measurable f) :
    ∫ x, f (-x) ∂(stdGaussian E) = ∫ x, f x ∂(stdGaussian E) := by
  have h := integral_map (μ := stdGaussian E) (φ := fun x : E => -x) (by fun_prop)
    (f := f) (hf.aestronglyMeasurable)
  rw [map_neg_stdGaussian] at h
  exact h.symm

/-- For an even `f ≥ 0`, a shift by `a` costs at most the factor `exp(-‖a‖² / 2)`. -/
theorem integral_shift_ge (a : E) {f : E → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (heven : ∀ x, f (-x) = f x) (hi : Integrable f (stdGaussian E))
    (his : Integrable (fun x => f (a + x)) (stdGaussian E)) :
    Real.exp (-(‖a‖ ^ 2 / 2)) * ∫ x, f x ∂(stdGaussian E)
      ≤ ∫ x, f (a + x) ∂(stdGaussian E) := by
  have hg := integrable_shift a hf his
  have hgm : Measurable fun x => tilt a x * f x := (measurable_tilt a).mul hf
  have hneg := integral_neg_stdGaussian hgm
  have hgn : Integrable (fun x => tilt a (-x) * f (-x)) (stdGaussian E) := by
    have h1 : Integrable (fun x => tilt a x * f x) ((stdGaussian E).map fun x => -x) := by
      rwa [map_neg_stdGaussian]
    exact (integrable_map_measure hgm.aestronglyMeasurable (by fun_prop)).1 h1
  rw [integral_shift a hf]
  have key : ∫ x, 2 * (Real.exp (-(‖a‖ ^ 2 / 2)) * f x) ∂(stdGaussian E)
      ≤ ∫ x, (tilt a x * f x + tilt a (-x) * f (-x)) ∂(stdGaussian E) := by
    refine integral_mono ((hi.const_mul _).const_mul _) (hg.add hgn) fun x => ?_
    simp only [heven, ← add_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (h0 x)
    simp only [tilt, inner_neg_right, sub_eq_add_neg, Real.exp_add]
    have h1 := Real.one_le_cosh ⟪a, x⟫
    rw [Real.cosh_eq] at h1
    have h2 := Real.exp_pos (-(‖a‖ ^ 2 / 2))
    nlinarith
  rw [integral_add hg hgn, hneg, integral_const_mul, integral_const_mul] at key
  linarith

end gaussian

end JepaIsotropy
