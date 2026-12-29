import JepaIsotropy.SoftBalancing

/-!
# Soft spectral balancing: the derivative of the field and its tangent trace

`hasFDerivAt_balVec` differentiates the field `h` of (eq:bal_field).  The tangent trace
`div_T h(T)` of (eq:bal_div) is the Gaussian average `E ⟨P_T(G), Dh(T)[P_T(G)]⟩`, computed in
`integral_tangent_div`.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {m p d : ℕ}

/-! ### Quadratic forms of a Gaussian vector -/

section general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma integrable_inner_inner (u w : E) :
    Integrable (fun x => ⟪u, x⟫ * ⟪w, x⟫) (stdGaussian E) :=
  (memLp_inner u).integrable_mul (memLp_inner w)

lemma integral_inner_inner (u w : E) : ∫ x, ⟪u, x⟫ * ⟪w, x⟫ ∂(stdGaussian E) = ⟪u, w⟫ := by
  have iu := (memLp_inner u).integrable_sq
  have iw := (memLp_inner w).integrable_sq
  have is := (memLp_inner (u + w)).integrable_sq
  have e : ∀ x : E, ⟪u, x⟫ * ⟪w, x⟫ = 2⁻¹ * (⟪u + w, x⟫ ^ 2 - ⟪u, x⟫ ^ 2 - ⟪w, x⟫ ^ 2) := by
    intro x; rw [inner_add_left]; ring
  have isu : Integrable (fun x : E => ⟪u + w, x⟫ ^ 2 - ⟪u, x⟫ ^ 2) (stdGaussian _) := is.sub iu
  simp only [e]
  rw [integral_const_mul, integral_sub isu iw, integral_sub is iu, integral_inner_sq,
    integral_inner_sq, integral_inner_sq, @norm_add_sq_real]
  ring

lemma integral_inner_clm (u : E) (l : E →L[ℝ] ℝ) :
    Integrable (fun x => ⟪u, x⟫ * l x) (stdGaussian E) ∧
      ∫ x, ⟪u, x⟫ * l x ∂(stdGaussian E) = l u := by
  have e : ∀ x, l x = ⟪(InnerProductSpace.toDual ℝ E).symm l, x⟫ := fun x => by simp
  simp only [e]
  exact ⟨integrable_inner_inner _ _, by rw [integral_inner_inner, real_inner_comm]⟩

end general

/-- The trace of a linear map in the standard coordinates. -/
noncomputable def tr (A : Vec m p →L[ℝ] Vec m p) : ℝ :=
  ∑ q, (A (EuclideanSpace.single q (1 : ℝ))) q

lemma integral_quadForm (A : Vec m p →L[ℝ] Vec m p) :
    Integrable (fun g => ⟪g, A g⟫) (stdGaussian (Vec m p)) ∧
      ∫ g, ⟪g, A g⟫ ∂(stdGaussian (Vec m p)) = tr A := by
  let l : Fin m × Fin p → Vec m p →L[ℝ] ℝ := fun q => (EuclideanSpace.proj q).comp A
  have e : ∀ g : Vec m p, ⟪g, A g⟫ = ∑ q, ⟪EuclideanSpace.single q (1 : ℝ), g⟫ * l q g := by
    intro g
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [l, EuclideanSpace.inner_single_left, mul_comm]
  simp only [e]
  refine ⟨integrable_finsetSum _ fun q _ => (integral_inner_clm _ (l q)).1, ?_⟩
  rw [integral_finsetSum _ fun q _ => (integral_inner_clm _ (l q)).1, tr]
  exact Finset.sum_congr rfl fun q _ => (integral_inner_clm _ (l q)).2

/-- `X ↦ A Xᵀ B`. -/
noncomputable def bal_tw (A B : Matrix (Fin m) (Fin p) ℝ) : Vec m p →L[ℝ] Vec m p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ofM (A * (toM x)ᵀ * B)
      map_add' := fun x y => by
        rw [toM_add, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]; rfl
      map_smul' := fun c x => by
        rw [toM_smul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl }

lemma tw_apply (A B : Matrix (Fin m) (Fin p) ℝ) (x : Vec m p) :
    bal_tw A B x = ofM (A * (toM x)ᵀ * B) := rfl

lemma lr_apply (P : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) (x : Vec m p) :
    lr P Q x = ofM (P * toM x * Q) := rfl

lemma toM_single (q : Fin m × Fin p) :
    toM (EuclideanSpace.single q (1 : ℝ)) = Matrix.single q.1 q.2 (1 : ℝ) := by
  ext i j
  simp only [toM_apply, PiLp.single_apply, Matrix.single_apply, Prod.ext_iff]
  exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl

lemma tr_lr (P : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) :
    tr (lr P Q) = P.trace * Q.trace := by
  rw [tr, Matrix.trace, Matrix.trace, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [lr_apply, ofM_apply, toM_single]
  simp [Matrix.mul_apply, Matrix.single_apply, Finset.sum_ite_eq, ite_and]

lemma tr_tw (A B : Matrix (Fin m) (Fin p) ℝ) : tr (bal_tw A B) = (Aᵀ * B).trace := by
  rw [tr, ← toM_ofM A, ← toM_ofM B, ← inner_eq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [tw_apply, ofM_apply, toM_single]
  simp [Matrix.mul_apply, Matrix.single_apply, Finset.sum_ite_eq, ite_and, mul_comm]

/-! ### The derivative of the field -/

/-- `x ↦ x xᵀ x`. -/
def bal_cub (x : Vec m p) : Vec m p := ofM (toM x * gram (toM x))

/-- The derivative of `x ↦ x xᵀ x`. -/
noncomputable def dcub (x : Vec m p) : Vec m p →L[ℝ] Vec m p :=
  lr 1 (gram (toM x)) + bal_tw (toM x) (toM x) + lr (toM x * (toM x)ᵀ) 1

lemma dcub_apply (x e : Vec m p) : dcub x e
    = ofM (toM e * gram (toM x) + toM x * (toM e)ᵀ * toM x + toM x * (toM x)ᵀ * toM e) := by
  have h : dcub x e = ofM ((1 : Matrix (Fin m) (Fin m) ℝ) * toM e * gram (toM x)
      + toM x * (toM e)ᵀ * toM x
      + toM x * (toM x)ᵀ * toM e * (1 : Matrix (Fin p) (Fin p) ℝ)) := rfl
  rw [h, Matrix.one_mul, Matrix.mul_one]

lemma fn_triple_le (a b c : Vec m p) :
    fn (toM a * (toM b)ᵀ * toM c) ≤ ‖a‖ * ‖b‖ * ‖c‖ := by
  refine (fn_mul_left _ _).trans ?_
  refine mul_le_mul ?_ le_rfl (fn_nonneg _) (by positivity)
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [norm_transpose]
  exact mul_le_mul (opNorm_le_fn _) (opNorm_le_fn _) (norm_nonneg _) (norm_nonneg _)

lemma hasFDerivAt_cub (x : Vec m p) : HasFDerivAt bal_cub (dcub x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun e : Vec m p => bal_cub (x + e) - bal_cub x - dcub x e) =O[𝓝 0] fun e => ‖e‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (3 * ‖x‖ + 1) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Vec m p) one_pos] with e he
    rw [mem_ball_zero_iff] at he
    have h1 : bal_cub (x + e) - bal_cub x - dcub x e
        = ofM (toM e * (toM e)ᵀ * toM x + toM e * (toM x)ᵀ * toM e + toM x * (toM e)ᵀ * toM e
          + toM e * (toM e)ᵀ * toM e) := by
      rw [dcub_apply]
      refine congrArg ofM (?_ : (toM x + toM e) * gram (toM x + toM e) - toM x * gram (toM x)
        - _ = _)
      simp only [gram, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      abel
    rw [h1, Real.norm_of_nonneg (by positivity)]
    refine (fn_add_le _ _).trans ?_
    have t1 := fn_add_le (toM e * (toM e)ᵀ * toM x + toM e * (toM x)ᵀ * toM e)
      (toM x * (toM e)ᵀ * toM e)
    have t2 := fn_add_le (toM e * (toM e)ᵀ * toM x) (toM e * (toM x)ᵀ * toM e)
    have t3 := fn_triple_le e e x
    have t4 := fn_triple_le e x e
    have t5 := fn_triple_le x e e
    have t6 := fn_triple_le e e e
    have t7 : ‖e‖ * ‖e‖ * ‖e‖ ≤ ‖e‖ ^ 2 := by nlinarith [sq_nonneg ‖e‖]
    linarith
  refine hO.trans_isLittleO ?_
  exact Asymptotics.isLittleO_norm_pow_id one_lt_two

/-- The field `h` on vectors. -/
noncomputable def balVec (x : Vec m p) : Vec m p := ofM (balField (toM x))

/-- `Tr((xᵀ x)²)`. -/
def quart (x : Vec m p) : ℝ := (gram (toM x) * gram (toM x)).trace

lemma inner_cub (x : Vec m p) : ⟪x, bal_cub x⟫ = quart x := by
  rw [inner_eq, bal_cub, toM_ofM, ← Matrix.mul_assoc]; rfl

lemma inner_dcub_self (x : Vec m p) : ⟪x, dcub x x⟫ = 3 * quart x := by
  have : dcub x x = (3 : ℝ) • bal_cub x := by
    rw [dcub_apply]
    refine congrArg ofM (?_ : _ = (3 : ℝ) • (toM x * gram (toM x)))
    simp only [gram, Matrix.mul_assoc]; module
  rw [this, inner_smul_right, inner_cub]

lemma balVec_eq (x : Vec m p) : balVec x
    = ((‖x‖ ^ 2) ^ 2)⁻¹ • bal_cub x - (((‖x‖ ^ 2) ^ 3)⁻¹ * ⟪x, bal_cub x⟫) • x := by
  have h : balField (toM x) = ((‖x‖ ^ 2) ^ 2)⁻¹ • (toM x * gram (toM x))
      - (((‖x‖ ^ 2) ^ 3)⁻¹ * ⟪x, bal_cub x⟫) • toM x := by
    rw [balField, inner_cub, norm_sq_eq, smul_sub, smul_smul, quart]
    congr 2
    rcases eq_or_ne (frobSq (toM x)) 0 with h0 | h0
    · simp [h0]
    · field_simp
  exact congrArg ofM h

lemma hasFDerivAt_pow_inv {x : Vec m p} (hx : x ≠ 0) (k : ℕ) :
    ∃ l : Vec m p →L[ℝ] ℝ, HasFDerivAt (fun y : Vec m p => ((‖y‖ ^ 2) ^ k)⁻¹) l x ∧
      ∀ e, l e = -(2 * k) * ((‖x‖ ^ 2) ^ (k + 1))⁻¹ * ⟪x, e⟫ := by
  have hr : 0 < ‖x‖ ^ 2 := by positivity
  have h1 : HasFDerivAt (fun y : Vec m p => ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
    simpa using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 : HasDerivAt (fun r : ℝ => (r ^ k)⁻¹) (-(k * (‖x‖ ^ 2) ^ (k - 1)) / ((‖x‖ ^ 2) ^ k) ^ 2)
      (‖x‖ ^ 2) := (hasDerivAt_pow k _).fun_inv (pow_pos hr k).ne'
  have h3 : HasFDerivAt (fun y : Vec m p => ((‖y‖ ^ 2) ^ k)⁻¹) _ x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun r : ℝ => (r ^ k)⁻¹) x h2 h1
  refine ⟨_, h3, fun e => ?_⟩
  have e1 : ((-(k * (‖x‖ ^ 2) ^ (k - 1)) / ((‖x‖ ^ 2) ^ k) ^ 2) • (2 • innerSL ℝ x)) e
      = (-(k * (‖x‖ ^ 2) ^ (k - 1)) / ((‖x‖ ^ 2) ^ k) ^ 2) * (2 * ⟪x, e⟫) := by
    simp
  refine e1.trans ?_
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel]
    field_simp
    ring

/-- The derivative of `h` at `x ≠ 0`.  Only the value of the functional `l` at `x` is needed. -/
lemma hasFDerivAt_balVec {x : Vec m p} (hx : x ≠ 0) :
    ∃ (L : Vec m p →L[ℝ] Vec m p) (l : Vec m p →L[ℝ] ℝ), HasFDerivAt balVec L x ∧
      l x = -2 * quart x * ((‖x‖ ^ 2) ^ 3)⁻¹ ∧
      ∀ e, L e = (-4 * ((‖x‖ ^ 2) ^ 3)⁻¹ * ⟪x, e⟫) • bal_cub x + ((‖x‖ ^ 2) ^ 2)⁻¹ • dcub x e
        - l e • x - (((‖x‖ ^ 2) ^ 3)⁻¹ * quart x) • e := by
  have hr : 0 < ‖x‖ ^ 2 := by positivity
  obtain ⟨l2, h2, h2e⟩ := hasFDerivAt_pow_inv hx 2
  obtain ⟨l3, h3, h3e⟩ := hasFDerivAt_pow_inv hx 3
  have hc := hasFDerivAt_cub x
  have hq : HasFDerivAt (fun y : Vec m p => ⟪y, bal_cub y⟫)
      (innerSL ℝ (bal_cub x) + (innerSL ℝ x).comp (dcub x)) x := by
    refine ((hasFDerivAt_id x).inner ℝ hc).congr_fderiv ?_
    ext e
    simp [fderivInnerCLM_apply, real_inner_comm, add_comm]
  set lb : Vec m p →L[ℝ] ℝ := ((‖x‖ ^ 2) ^ 3)⁻¹ • (innerSL ℝ (bal_cub x) + (innerSL ℝ x).comp (dcub x))
    + ⟪x, bal_cub x⟫ • l3 with hlb
  have hb : HasFDerivAt (fun y : Vec m p => ((‖y‖ ^ 2) ^ 3)⁻¹ * ⟪y, bal_cub y⟫) lb x := h3.mul hq
  have h := (h2.smul hc).sub (hb.smul (hasFDerivAt_id x))
  refine ⟨_, lb, h.congr_of_eventuallyEq (Eventually.of_forall fun y => balVec_eq y), ?_,
    fun e => ?_⟩
  · have e1 : lb x = ((‖x‖ ^ 2) ^ 3)⁻¹ * (⟪bal_cub x, x⟫ + ⟪x, dcub x x⟫) + ⟪x, bal_cub x⟫ * l3 x := rfl
    rw [e1, h3e, inner_dcub_self, real_inner_comm, inner_cub, real_inner_self_eq_norm_sq]
    field_simp
    norm_num
    ring
  · have e1 : (((‖x‖ ^ 2) ^ 2)⁻¹ • dcub x + l2.smulRight (bal_cub x)
        - ((((‖x‖ ^ 2) ^ 3)⁻¹ * ⟪x, bal_cub x⟫) • ContinuousLinearMap.id ℝ (Vec m p)
          + lb.smulRight (id x))) e
        = ((‖x‖ ^ 2) ^ 2)⁻¹ • dcub x e + l2 e • bal_cub x
          - ((((‖x‖ ^ 2) ^ 3)⁻¹ * ⟪x, bal_cub x⟫) • e + lb e • x) := rfl
    refine e1.trans ?_
    rw [h2e, inner_cub]
    norm_num
    abel

/-! ### The tangent trace -/

/-- The pseudoinverse of `exists_pInv`, with the trace of the projections. -/
lemma exists_pInv_trace (hd : 0 < d) {M : Matrix (Fin m) (Fin p) ℝ} (hM : M.rank = d) :
    ∃ Md Pu Pv, PInv d M Md Pu Pv (sing M (d - 1))⁻¹ ∧ Pu.trace = d ∧ Pv.trace = d := by
  obtain ⟨V, hV⟩ := exists_isRightSVD M
  have hpos : ∀ i < d, 0 < lam M i := fun i hi => lam_pos_of_lt_rank (by omega)
  have hs : 0 < sing M (d - 1) := Real.sqrt_pos.2 (hpos _ (by omega))
  have hvv := pinv_mul hV hpos
  have hM' : M * topProj V d = M := mul_topProj_of_rank_le hV hM.le
  have hml : M * pinv M V d * M = M := by rw [left_mul hV hpos, trunc, hM']
  have hdl := topProj_mul_pinv (r := d) hV
  have hdp : d ≤ p := by rw [← hM]; simpa using M.rank_le_width
  have htr : (topProj V d).trace = d := by rw [trace_topProj hV.orth, min_eq_left hdp]
  refine ⟨pinv M V d, M * pinv M V d, topProj V d, ⟨rfl, hvv, left_isProj hV hpos,
    topProj_isProj hV.orth d, hM', hml, hdl, ?_, ?_, norm_pinv_le hV hd hs⟩, ?_, htr⟩
  · rw [← Matrix.mul_assoc, hvv, hdl]
  · calc d = M.rank := hM.symm
      _ = (M * topProj V d).rank := by rw [hM']
      _ ≤ _ := Matrix.rank_mul_le_right _ _
  · rw [Matrix.trace_mul_comm, hvv, htr]

/-- `P_M` as a linear map. -/
noncomputable def tangL (Pu : Matrix (Fin m) (Fin m) ℝ) (Pv : Matrix (Fin p) (Fin p) ℝ) :
    Vec m p →L[ℝ] Vec m p :=
  ContinuousLinearMap.id ℝ _ - lr (1 - Pu) (1 - Pv)

lemma tangL_apply (Pu : Matrix (Fin m) (Fin m) ℝ) (Pv : Matrix (Fin p) (Fin p) ℝ) (x : Vec m p) :
    tangL Pu Pv x = ofM (tang Pu Pv (toM x)) := by
  rw [tang_eq]; rfl

section trace

variable {M : Matrix (Fin m) (Fin p) ℝ} {Md : Matrix (Fin p) (Fin m) ℝ}
  {Pu : Matrix (Fin m) (Fin m) ℝ} {Pv : Matrix (Fin p) (Fin p) ℝ} {κ : ℝ}

lemma PInv.mul_perp (h : PInv d M Md Pu Pv κ) : M * (1 - Pv) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, h.mr, sub_self]

lemma PInv.perp_mul (h : PInv d M Md Pu Pv κ) : (1 - Pu) * M = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, h.ml, sub_self]

lemma PInv.adjoint_tangL (h : PInv d M Md Pu Pv κ) (x y : Vec m p) :
    ⟪tangL Pu Pv x, y⟫ = ⟪x, tangL Pu Pv y⟫ := by
  have h1 : ContinuousLinearMap.adjoint (lr (1 - Pu) (1 - Pv) : Vec m p →L[ℝ] Vec m p)
      = lr (1 - Pu) (1 - Pv) := by rw [adjoint_lr, h.pu.compl.symm, h.pv.compl.symm]
  change ⟪x - lr (1 - Pu) (1 - Pv) x, y⟫ = ⟪x, y - lr (1 - Pu) (1 - Pv) y⟫
  rw [inner_sub_left, inner_sub_right]
  nth_rewrite 1 [← h1]
  rw [ContinuousLinearMap.adjoint_inner_left]

lemma PInv.tangL_idem (h : PInv d M Md Pu Pv κ) (x : Vec m p) :
    tangL Pu Pv (tangL Pu Pv x) = tangL Pu Pv x := by
  have h1 : lr (1 - Pu) (1 - Pv) (lr (1 - Pu) (1 - Pv) x) = lr (1 - Pu) (1 - Pv) x := by
    refine congrArg ofM (?_ : (1 - Pu) * ((1 - Pu) * toM x * (1 - Pv)) * (1 - Pv)
      = (1 - Pu) * toM x * (1 - Pv))
    rw [show (1 - Pu) * ((1 - Pu) * toM x * (1 - Pv)) * (1 - Pv)
      = ((1 - Pu) * (1 - Pu)) * toM x * ((1 - Pv) * (1 - Pv)) by simp only [Matrix.mul_assoc],
      h.pu.compl.idem, h.pv.compl.idem]
  change (x - lr (1 - Pu) (1 - Pv) x) - lr (1 - Pu) (1 - Pv) (x - lr (1 - Pu) (1 - Pv) x)
    = x - lr (1 - Pu) (1 - Pv) x
  rw [map_sub, h1, sub_self, sub_zero]

/-- A matrix `X` with `X (1 - P_V) = 0` lies in the tangent space. -/
lemma tangL_fix {X : Matrix (Fin m) (Fin p) ℝ} (hX : X * (1 - Pv) = 0) :
    tangL Pu Pv (ofM X) = ofM X := by
  have h1 : lr (1 - Pu) (1 - Pv) (ofM X) = 0 := by
    refine congrArg ofM (?_ : (1 - Pu) * X * (1 - Pv) = 0)
    rw [Matrix.mul_assoc, hX, Matrix.mul_zero]
  change ofM X - lr (1 - Pu) (1 - Pv) (ofM X) = _
  rw [h1, sub_zero]

lemma tangL_fix_left {X : Matrix (Fin m) (Fin p) ℝ} (hX : (1 - Pu) * X = 0) :
    tangL Pu Pv (ofM X) = ofM X := by
  have h1 : lr (1 - Pu) (1 - Pv) (ofM X) = 0 := by
    refine congrArg ofM (?_ : (1 - Pu) * X * (1 - Pv) = 0)
    rw [hX, Matrix.zero_mul]
  change ofM X - lr (1 - Pu) (1 - Pv) (ofM X) = _
  rw [h1, sub_zero]

lemma PInv.tangL_dcub (h : PInv d M Md Pu Pv κ) (y : Vec m p) :
    tangL Pu Pv (dcub (ofM M) y) = dcub (ofM M) y := by
  have h2 : dcub (ofM M) y
      = ofM (toM y * gram M + M * (toM y)ᵀ * M) + ofM (M * (Mᵀ * toM y)) := by
    rw [dcub_apply, toM_ofM, Matrix.mul_assoc M Mᵀ]; rfl
  rw [h2, map_add, tangL_fix, tangL_fix_left]
  · rw [← Matrix.mul_assoc, h.perp_mul, Matrix.zero_mul]
  · rw [gram, Matrix.add_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ M, h.mul_perp,
      Matrix.mul_zero, Matrix.mul_assoc _ M, h.mul_perp, Matrix.mul_zero, add_zero]

lemma PInv.dcub_perp (h : PInv d M Md Pu Pv κ) (g : Vec m p) :
    dcub (ofM M) (lr (1 - Pu) (1 - Pv) g) = 0 := by
  rw [dcub_apply, toM_ofM, toM_lr]
  have h5 : (1 - Pv) * Mᵀ = 0 := by
    have := congrArg Matrix.transpose h.mul_perp
    rwa [Matrix.transpose_mul, h.pv.compl.symm, Matrix.transpose_zero] at this
  have h6 : Mᵀ * (1 - Pu) = 0 := by
    have := congrArg Matrix.transpose h.perp_mul
    rwa [Matrix.transpose_mul, h.pu.compl.symm, Matrix.transpose_zero] at this
  have a1 : (1 - Pu) * toM g * (1 - Pv) * gram M = 0 := by
    rw [gram, Matrix.mul_assoc _ (1 - Pv), ← Matrix.mul_assoc (1 - Pv), h5, Matrix.zero_mul,
      Matrix.mul_zero]
  have a2 : M * ((1 - Pu) * toM g * (1 - Pv))ᵀ * M = 0 := by
    rw [Matrix.transpose_mul, h.pv.compl.symm, ← Matrix.mul_assoc, h.mul_perp,
      Matrix.zero_mul, Matrix.zero_mul]
  have a3 : M * Mᵀ * ((1 - Pu) * toM g * (1 - Pv)) = 0 := by
    rw [Matrix.mul_assoc M, Matrix.mul_assoc (1 - Pu), ← Matrix.mul_assoc Mᵀ, h6,
      Matrix.zero_mul, Matrix.mul_zero]
  rw [a1, a2, a3, add_zero, add_zero]; rfl

lemma tr_dcub (M : Matrix (Fin m) (Fin p) ℝ) : tr (dcub (ofM M)) = (m + p + 1) * frobSq M := by
  have : tr (dcub (ofM M)) = tr (lr (1 : Matrix (Fin m) (Fin m) ℝ) (gram M)) + tr (bal_tw M M)
      + tr (lr (M * Mᵀ) (1 : Matrix (Fin p) (Fin p) ℝ)) := by
    simp only [tr, ← Finset.sum_add_distrib]; rfl
  rw [this, tr_lr, tr_tw, tr_lr, Matrix.trace_one, Matrix.trace_one, Fintype.card_fin,
    Fintype.card_fin, Matrix.trace_mul_comm M, gram, ← frobSq_eq_trace]
  ring

/-- `E ⟨P(G), D(x xᵀ x)[P(G)]⟩ = (m + p + 1) ‖M‖_F²`. -/
lemma PInv.integral_dcub (h : PInv d M Md Pu Pv κ) :
    Integrable (fun g : Vec m p => ⟪tangL Pu Pv g, dcub (ofM M) (tangL Pu Pv g)⟫)
        (stdGaussian (Vec m p)) ∧
      ∫ g : Vec m p, ⟪tangL Pu Pv g, dcub (ofM M) (tangL Pu Pv g)⟫ ∂(stdGaussian (Vec m p))
        = (m + p + 1) * frobSq M := by
  have e : ∀ g : Vec m p, ⟪tangL Pu Pv g, dcub (ofM M) (tangL Pu Pv g)⟫
      = ⟪g, dcub (ofM M) g⟫ := by
    intro g
    rw [h.adjoint_tangL, h.tangL_dcub]
    have h1 : tangL Pu Pv g = g - lr (1 - Pu) (1 - Pv) g := rfl
    rw [h1, map_sub, h.dcub_perp, sub_zero]
  simp only [e]
  obtain ⟨i, hi⟩ := integral_quadForm (dcub (ofM M))
  exact ⟨i, hi.trans (tr_dcub M)⟩

/-- `E ‖P(G)‖² = m p - (m - d)(p - d)`. -/
lemma PInv.integral_tang_sq (h : PInv d M Md Pu Pv κ) (hu : Pu.trace = d) (hv : Pv.trace = d) :
    Integrable (fun g : Vec m p => ⟪tangL Pu Pv g, tangL Pu Pv g⟫) (stdGaussian (Vec m p)) ∧
      ∫ g : Vec m p, ⟪tangL Pu Pv g, tangL Pu Pv g⟫ ∂(stdGaussian (Vec m p))
        = d * (m + p - d) := by
  have e : ∀ g : Vec m p, ⟪tangL Pu Pv g, tangL Pu Pv g⟫ = ⟪g, tangL Pu Pv g⟫ := fun g => by
    rw [h.adjoint_tangL, h.tangL_idem]
  simp only [e]
  obtain ⟨i, hi⟩ := integral_quadForm (tangL Pu Pv)
  refine ⟨i, hi.trans ?_⟩
  have h1 : tr (tangL Pu Pv) = tr (lr (1 : Matrix (Fin m) (Fin m) ℝ) (1 : Matrix (Fin p) (Fin p) ℝ))
      - tr (lr (1 - Pu) (1 - Pv)) := by
    simp only [tr, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [lr_apply 1 1, Matrix.one_mul, Matrix.mul_one]; rfl
  rw [h1, tr_lr, tr_lr, Matrix.trace_sub, Matrix.trace_sub, hu, hv, Matrix.trace_one,
    Matrix.trace_one, Fintype.card_fin, Fintype.card_fin]
  ring

/-- **(eq:bal_div).**  `E ⟨P(G), Dh(M)[P(G)]⟩ = (m + p + 1) / r - (k + 2) Tr((Mᵀ M)²) / r³` with
`r = ‖M‖_F²` and `k = d (m + p - d)`. -/
theorem PInv.integral_tangent_div (h : PInv d M Md Pu Pv κ) (hu : Pu.trace = d) (hv : Pv.trace = d)
    (hM : 0 < frobSq M) {L : Vec m p →L[ℝ] Vec m p} (hL : HasFDerivAt balVec L (ofM M)) :
    Integrable (fun g : Vec m p => ⟪tangL Pu Pv g, L (tangL Pu Pv g)⟫) (stdGaussian (Vec m p)) ∧
      ∫ g : Vec m p, ⟪tangL Pu Pv g, L (tangL Pu Pv g)⟫ ∂(stdGaussian (Vec m p))
        = (m + p + 1) / frobSq M
          - (d * (m + p - d) + 2) * (gram M * gram M).trace / frobSq M ^ 3 := by
  have hr : ‖ofM M‖ ^ 2 = frobSq M := norm_sq_eq _
  have hx : ofM M ≠ 0 := by
    intro h0; rw [h0] at hr; simp at hr; linarith
  obtain ⟨L', l, hL', hl, hLe⟩ := hasFDerivAt_balVec hx
  obtain rfl := hL.unique hL'
  have hPx : tangL Pu Pv (ofM M) = ofM M := tangL_fix h.mul_perp
  have hPc : tangL Pu Pv (bal_cub (ofM M)) = bal_cub (ofM M) := by
    refine tangL_fix ?_
    rw [toM_ofM, gram, ← Matrix.mul_assoc, Matrix.mul_assoc _ M, h.mul_perp, Matrix.mul_zero]
  set r := frobSq M with hrd
  set x := ofM M with hxd
  have hq : quart x = (gram M * gram M).trace := rfl
  rw [← hq]
  simp only [hr] at hLe hl
  have e : ∀ g : Vec m p, ⟪tangL Pu Pv g, L (tangL Pu Pv g)⟫
      = -4 * (r ^ 3)⁻¹ * (⟪x, g⟫ * ⟪bal_cub x, g⟫)
        + (r ^ 2)⁻¹ * ⟪tangL Pu Pv g, dcub x (tangL Pu Pv g)⟫
        - ⟪x, g⟫ * (l.comp (tangL Pu Pv)) g
        - (r ^ 3)⁻¹ * quart x * ⟪tangL Pu Pv g, tangL Pu Pv g⟫ := by
    intro g
    have h1 : ⟪x, tangL Pu Pv g⟫ = ⟪x, g⟫ := by rw [← h.adjoint_tangL, hPx]
    have h2 : ⟪tangL Pu Pv g, bal_cub x⟫ = ⟪bal_cub x, g⟫ := by
      rw [h.adjoint_tangL, hPc, real_inner_comm]
    have h3 : ⟪tangL Pu Pv g, x⟫ = ⟪x, g⟫ := by rw [real_inner_comm, h1]
    rw [hLe]
    simp only [inner_sub_right, inner_add_right, inner_smul_right, h1, h2, h3,
      ContinuousLinearMap.comp_apply]
    ring
  simp only [e]
  have i1 := (integrable_inner_inner x (bal_cub x)).const_mul (-4 * (r ^ 3)⁻¹)
  have i2 := h.integral_dcub.1.const_mul (r ^ 2)⁻¹
  have i3 := (integral_inner_clm x (l.comp (tangL Pu Pv))).1
  have i4 := (h.integral_tang_sq hu hv).1.const_mul ((r ^ 3)⁻¹ * quart x)
  have i12 : Integrable (fun g : Vec m p => -4 * (r ^ 3)⁻¹ * (⟪x, g⟫ * ⟪bal_cub x, g⟫)
        + (r ^ 2)⁻¹ * ⟪tangL Pu Pv g, dcub x (tangL Pu Pv g)⟫) (stdGaussian (Vec m p)) := i1.add i2
  have i123 : Integrable (fun g : Vec m p => -4 * (r ^ 3)⁻¹ * (⟪x, g⟫ * ⟪bal_cub x, g⟫)
        + (r ^ 2)⁻¹ * ⟪tangL Pu Pv g, dcub x (tangL Pu Pv g)⟫
        - ⟪x, g⟫ * (l.comp (tangL Pu Pv)) g) (stdGaussian (Vec m p)) := i12.sub i3
  refine ⟨i123.sub i4, ?_⟩
  rw [integral_sub i123 i4, integral_sub i12 i3, integral_add i1 i2, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_inner_inner, h.integral_dcub.2,
    (h.integral_tang_sq hu hv).2, (integral_inner_clm x (l.comp (tangL Pu Pv))).2, inner_cub,
    ContinuousLinearMap.comp_apply, hPx, hl, ← hrd]
  field_simp
  ring

/-- **(eq:bal_disp).**  `‖h(M)‖² = Tr(S³) / r⁴ - Tr(S²)² / r⁵` with `S = Mᵀ M`. -/
lemma norm_balVec_sq (hM : 0 < frobSq M) : ‖balVec (ofM M)‖ ^ 2
    = (gram M * gram M * gram M).trace / frobSq M ^ 4
      - (gram M * gram M).trace ^ 2 / frobSq M ^ 5 := by
  have hr : ‖ofM M‖ ^ 2 = frobSq M := norm_sq_eq _
  have h1 : ‖bal_cub (ofM M)‖ ^ 2 = (gram M * gram M * gram M).trace := by
    rw [← real_inner_self_eq_norm_sq, inner_eq, bal_cub, toM_ofM, toM_ofM, Matrix.transpose_mul,
      show (gram M)ᵀ = gram M by simp [gram]]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Mᵀ, ← gram]
  rw [balVec_eq, @norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, inner_smul_left,
    inner_smul_right, h1, hr, inner_cub, real_inner_comm, inner_cub]
  simp only [Real.norm_eq_abs, sq_abs, conj_trivial]
  change _ = _ / frobSq M ^ 4 - (quart (ofM M)) ^ 2 / _
  field_simp
  ring

end trace

end JepaIsotropy
