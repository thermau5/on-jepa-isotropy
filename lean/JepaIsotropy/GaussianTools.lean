import Mathlib

/-!
# Gaussian measures and best approximations

Tools for Lemma C.5: density, shift and splitting of the standard Gaussian measure, and best
approximation from a cone in a Euclidean space.
-/

namespace JepaIsotropy

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The standard Gaussian measure -/

/-- The normalizing constant. -/
noncomputable def gaussConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ :=
  ((2 * Real.pi) ^ (Module.finrank ℝ E / 2 : ℝ))⁻¹

lemma gaussConst_pos : 0 < gaussConst E := by
  rw [gaussConst]; positivity

/-- The Lebesgue density of the standard Gaussian. -/
noncomputable def gaussDens (x : E) : ℝ := gaussConst E * Real.exp (-(1 / 2) * ‖x‖ ^ 2)

lemma gaussDens_pos (x : E) : 0 < gaussDens x := mul_pos gaussConst_pos (Real.exp_pos _)

lemma continuous_gaussDens : Continuous (gaussDens : E → ℝ) := by
  unfold gaussDens; fun_prop

lemma integrable_gaussDens : Integrable (gaussDens : E → ℝ) volume := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (1 / 2 : ℂ))
    (by norm_num) 0 0
  have h1 := (h.re).const_mul (gaussConst E)
  refine h1.congr (Eventually.of_forall fun x => ?_)
  have e : cexp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * ((⟪(0 : E), x⟫ : ℝ) : ℂ))
      = ((Real.exp (-(1 / 2) * ‖x‖ ^ 2) : ℝ) : ℂ) := by
    push_cast; simp
  simp only [e, gaussDens]
  rw [show RCLike.re ((Real.exp (-(1 / 2) * ‖x‖ ^ 2) : ℝ) : ℂ) = Real.exp (-(1 / 2) * ‖x‖ ^ 2)
    from Complex.ofReal_re _]

theorem stdGaussian_eq_withDensity :
    stdGaussian E = volume.withDensity fun x => ENNReal.ofReal (gaussDens x) := by
  have hfin : IsFiniteMeasure (volume.withDensity fun x : E => ENNReal.ofReal (gaussDens x)) :=
    isFiniteMeasure_withDensity_ofReal integrable_gaussDens.2
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_stdGaussian, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_gaussDens.measurable.ennreal_ofReal) (by simp)]
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) (b := (1 / 2 : ℂ))
    (by norm_num) I t
  have e : ∀ x : E, (ENNReal.ofReal (gaussDens x)).toReal • cexp ((⟪x, t⟫ : ℝ) * I)
      = (gaussConst E : ℂ)
        * cexp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 + I * ((⟪t, x⟫ : ℝ) : ℂ)) := by
    intro x
    rw [ENNReal.toReal_ofReal (gaussDens_pos x).le, gaussDens, Complex.real_smul, Complex.exp_add,
      real_inner_comm x t]
    push_cast
    ring_nf
  simp only [e]
  rw [integral_const_mul, h]
  have hc : (gaussConst E : ℂ) * ((Real.pi : ℂ) / (1 / 2)) ^ (Module.finrank ℝ E / 2 : ℂ) = 1 := by
    have h1 : ((Real.pi : ℂ) / (1 / 2)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [h1, show (Module.finrank ℝ E / 2 : ℂ) = ((Module.finrank ℝ E / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul, gaussConst,
      inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  rw [← mul_assoc, hc, one_mul]
  congr 1
  rw [Complex.I_sq]
  ring

instance : Measure.IsOpenPosMeasure (stdGaussian E) := by
  refine Measure.AbsolutelyContinuous.isOpenPosMeasure (μ := (volume : Measure E)) ?_
  rw [stdGaussian_eq_withDensity]
  refine withDensity_absolutelyContinuous' continuous_gaussDens.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun x => ?_)
  simpa using gaussDens_pos x

lemma stdGaussian_absolutelyContinuous : stdGaussian E ≪ volume := by
  rw [stdGaussian_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

/-- The density of the shifted Gaussian relative to the Gaussian. -/
noncomputable def tilt (a x : E) : ℝ := Real.exp (⟪a, x⟫ - ‖a‖ ^ 2 / 2)

lemma tilt_pos (a x : E) : 0 < tilt a x := Real.exp_pos _

lemma measurable_tilt (a : E) : Measurable (tilt a) := by
  have : Continuous (tilt a) := by unfold tilt; fun_prop
  exact this.measurable

lemma gaussDens_shift (a x : E) : gaussDens (x - a) = gaussDens x * tilt a x := by
  rw [gaussDens, gaussDens, tilt, mul_assoc, ← Real.exp_add, @norm_sub_sq_real, real_inner_comm]
  congr 2
  ring

/-- `E f(a + G) = E f(G) exp(⟨a, G⟩ - ‖a‖² / 2)` for `f ≥ 0`. -/
theorem lintegral_shift (a : E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (a + x) ∂(stdGaussian E) = ∫⁻ x, ENNReal.ofReal (tilt a x) * f x ∂(stdGaussian E) := by
  have hd : Measurable fun x : E => ENNReal.ofReal (gaussDens x) :=
    continuous_gaussDens.measurable.ennreal_ofReal
  have ht : Measurable fun x : E => ENNReal.ofReal (tilt a x) := (measurable_tilt a).ennreal_ofReal
  rw [stdGaussian_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ hd (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ hd (by fun_prop)]
  have h := lintegral_add_left_eq_self (μ := (volume : Measure E))
    (fun x => ENNReal.ofReal (gaussDens (x - a)) * f x) a
  simp only [add_sub_cancel_left] at h
  simp only [Pi.mul_apply]
  rw [h]
  refine lintegral_congr fun x => ?_
  rw [gaussDens_shift, ENNReal.ofReal_mul (gaussDens_pos x).le, mul_assoc]

/-- The shifted Gaussian as a measure. -/
theorem map_shift (a : E) : (stdGaussian E).map (fun x => a + x)
    = (stdGaussian E).withDensity fun x => ENNReal.ofReal (tilt a x) := by
  ext s hs
  have h := lintegral_shift a (measurable_one.indicator hs)
  rw [Measure.map_apply (by fun_prop) hs, withDensity_apply _ hs, ← lintegral_indicator hs]
  have e1 : ∫⁻ x, s.indicator (1 : E → ℝ≥0∞) (a + x) ∂(stdGaussian E)
      = stdGaussian E ((fun x => a + x) ⁻¹' s) := by
    rw [← lintegral_indicator_one (hs.preimage (by fun_prop))]
    rfl
  rw [← e1, h]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s <;> simp [hx]

lemma map_neg_stdGaussian : (stdGaussian E).map (fun x => -x) = stdGaussian E :=
  stdGaussian_map (LinearIsometryEquiv.neg ℝ)

/-- If `‖A† t‖² + ‖B† t‖² = ‖t‖²` then `A x + B y` is standard Gaussian for independent
standard Gaussian `x` and `y`. -/
theorem map_split (A B : E →L[ℝ] E)
    (h : ∀ t, ‖ContinuousLinearMap.adjoint A t‖ ^ 2 + ‖ContinuousLinearMap.adjoint B t‖ ^ 2
      = ‖t‖ ^ 2) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun q => A q.1 + B q.2) = stdGaussian E := by
  have hm : Measurable fun q : E × E => A q.1 + B q.2 := by fun_prop
  have : IsProbabilityMeasure
      (((stdGaussian E).prod (stdGaussian E)).map (fun q => A q.1 + B q.2)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have e : ∀ q : E × E, cexp ((⟪A q.1 + B q.2, t⟫ : ℝ) * I)
      = cexp ((⟪q.1, ContinuousLinearMap.adjoint A t⟫ : ℝ) * I)
        * cexp ((⟪q.2, ContinuousLinearMap.adjoint B t⟫ : ℝ) * I) := by
    intro q
    rw [← Complex.exp_add, inner_add_left, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right]
    push_cast
    ring_nf
  simp only [e]
  rw [integral_prod_mul (μ := stdGaussian E) (ν := stdGaussian E)
    (fun x => cexp ((⟪x, ContinuousLinearMap.adjoint A t⟫ : ℝ) * I))
    (fun x => cexp ((⟪x, ContinuousLinearMap.adjoint B t⟫ : ℝ) * I)),
    ← charFun_apply, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian,
    charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have h1 : ((‖ContinuousLinearMap.adjoint A t‖ : ℂ) ^ 2
      + (‖ContinuousLinearMap.adjoint B t‖ : ℂ) ^ 2) = (‖t‖ : ℂ) ^ 2 := by exact_mod_cast h t
  rw [← h1]
  ring

lemma memLp_inner (u : E) : MemLp (fun x : E => ⟪u, x⟫) 2 (stdGaussian E) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian E)).const_inner u

lemma integral_inner_sq (u : E) : ∫ x, ⟪u, x⟫ ^ 2 ∂(stdGaussian E) = ‖u‖ ^ 2 := by
  have h := variance_dual_stdGaussian (E := E) (innerSL ℝ u)
  have h0 := integral_strongDual_stdGaussian (E := E) (innerSL ℝ u)
  have hm : MemLp (⇑(innerSL ℝ u)) 2 (stdGaussian E) := memLp_inner u
  rw [variance_eq_sub hm, h0] at h
  simpa using h

/-! ### Best approximation from a cone -/

section

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `y` is a best approximation of `x` from `K`. -/
def IsBest (K : Set E) (x y : E) : Prop := y ∈ K ∧ ∀ z ∈ K, ‖x - y‖ ≤ ‖x - z‖

lemma IsBest.infDist {K : Set E} {x y : E} (h : IsBest K x y) : Metric.infDist x K = ‖x - y‖ := by
  refine le_antisymm (by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x) h.1) ?_
  refine (Metric.le_infDist ⟨y, h.1⟩).2 fun z hz => ?_
  rw [dist_eq_norm]
  exact h.2 z hz

/-- From a cone, the residual is orthogonal to the best approximation. -/
lemma IsBest.orth {K : Set E} (hK : ∀ (c : ℝ), ∀ y ∈ K, c • y ∈ K) {x y : E} (h : IsBest K x y) :
    ⟪y, x - y⟫ = 0 := by
  have key : ∀ t : ℝ, 0 ≤ t ^ 2 * ‖y‖ ^ 2 - 2 * t * ⟪y, x - y⟫ := by
    intro t
    have h1 := h.2 _ (hK (1 + t) y h.1)
    have e : x - (1 + t) • y = (x - y) - t • y := by rw [add_smul, one_smul]; abel
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [e, @norm_sub_sq_real _ _ _ (x - y) (t • y), inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, real_inner_comm] at h2
    linarith
  by_contra hne
  set s := ⟪y, x - y⟫ with hs
  rcases eq_or_ne ‖y‖ 0 with h0 | h0
  · exact hne (by rw [hs, norm_eq_zero.1 h0, inner_zero_left])
  · have h1 := key (s / ‖y‖ ^ 2)
    have h2 : (s / ‖y‖ ^ 2) ^ 2 * ‖y‖ ^ 2 - 2 * (s / ‖y‖ ^ 2) * s = -(s ^ 2 / ‖y‖ ^ 2) := by
      field_simp; ring
    rw [h2] at h1
    have : 0 < s ^ 2 / ‖y‖ ^ 2 := by positivity
    linarith

/-- The potential whose gradient is the best approximation. -/
noncomputable def pot (K : Set E) (x : E) : ℝ := (‖x‖ ^ 2 - Metric.infDist x K ^ 2) / 2

lemma pot_ge {K : Set E} (x : E) {z : E} (hz : z ∈ K) : ⟪z, x⟫ - ‖z‖ ^ 2 / 2 ≤ pot K x := by
  have h1 : Metric.infDist x K ≤ ‖x - z‖ := by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x) hz
  have h2 := pow_le_pow_left₀ Metric.infDist_nonneg h1 2
  rw [@norm_sub_sq_real, real_inner_comm] at h2
  rw [pot]
  linarith

lemma IsBest.pot_eq {K : Set E} {x y : E} (h : IsBest K x y) :
    pot K x = ⟪y, x⟫ - ‖y‖ ^ 2 / 2 := by
  rw [pot, h.infDist, @norm_sub_sq_real, real_inner_comm]
  ring

/-- Where the potential is differentiable, its gradient is every best approximation. -/
theorem IsBest.fderiv_eq {K : Set E} {x y : E} (h : IsBest K x y)
    (hd : DifferentiableAt ℝ (pot K) x) : fderiv ℝ (pot K) x = innerSL ℝ y := by
  have h1 : HasFDerivAt (fun z => pot K z - ⟪y, z⟫) (fderiv ℝ (pot K) x - innerSL ℝ y) x :=
    hd.hasFDerivAt.sub (innerSL ℝ y).hasFDerivAt
  have h2 : IsLocalMin (fun z => pot K z - ⟪y, z⟫) x := by
    refine Eventually.of_forall fun z => ?_
    have h3 := pot_ge z h.1
    have h4 := h.pot_eq
    simp only
    linarith
  exact sub_eq_zero.1 (h2.hasFDerivAt_eq_zero h1)

lemma IsBest.unique {K : Set E} {x y z : E} (hy : IsBest K x y) (hz : IsBest K x z)
    (hd : DifferentiableAt ℝ (pot K) x) : y = z := by
  have h := (hy.fderiv_eq hd).symm.trans (hz.fderiv_eq hd)
  refine ext_inner_right ℝ fun w => ?_
  simpa using DFunLike.congr_fun h w

end

lemma ae_differentiable_pot (K : Set E) :
    ∀ᵐ x ∂(stdGaussian E), DifferentiableAt ℝ (pot K) x := by
  refine stdGaussian_absolutelyContinuous.ae_le ?_
  filter_upwards [(Metric.lipschitz_infDist_pt K).ae_differentiableAt (μ := volume)] with x hx
  unfold pot
  have h1 : DifferentiableAt ℝ (fun y : E => ‖y‖ ^ 2) x := differentiableAt_id.norm_sq ℝ
  have h2 : DifferentiableAt ℝ (fun y : E => Metric.infDist y K ^ 2) x := hx.pow 2
  have h3 : DifferentiableAt ℝ (fun y : E => ‖y‖ ^ 2 - Metric.infDist y K ^ 2) x := h1.sub h2
  simpa only [div_eq_mul_inv] using h3.mul_const (2 : ℝ)⁻¹

/-- The gradient of the potential, a measurable choice of best approximation. -/
noncomputable def grad (K : Set E) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (pot K) x)

lemma measurable_grad (K : Set E) : Measurable (grad K) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ (pot K))

lemma IsBest.grad_eq {K : Set E} {x y : E} (h : IsBest K x y)
    (hd : DifferentiableAt ℝ (pot K) x) : grad K x = y := by
  rw [grad, h.fderiv_eq hd, LinearIsometryEquiv.symm_apply_eq]
  rfl

end JepaIsotropy
