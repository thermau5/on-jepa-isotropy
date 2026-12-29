import JepaIsotropy.LowRank

/-!
# Interpolation and Gaussian shifts for Lemma C.4

`exists_weights` recovers a polynomial of degree at most `D` on `[0, 1]` from its first two
coefficients and its values at `D + 1` nodes, with weights of size `O(z²)`.
`shift_taylor` expands `E g(a + G)` to first order in `a` with an error quadratic in `a`, for a
function `g` that is only bounded by a power.
-/

namespace JepaIsotropy

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

/-! ### Interpolation -/

/-- The nodes `i / (D + 1)`. -/
noncomputable def node (D i : ℕ) : ℝ := i / (D + 1)

lemma node_mem {D i : ℕ} (hi : i ∈ Finset.range (D + 1)) : 0 ≤ node D i ∧ node D i ≤ 1 := by
  have h : (i : ℝ) ≤ D + 1 := by exact_mod_cast (Finset.mem_range.1 hi).le
  exact ⟨by unfold node; positivity, div_le_one_of_le₀ h (by positivity)⟩

lemma exists_basis (D : ℕ) : ∃ b : ℕ → Polynomial ℝ,
    (∀ i ∈ Finset.range (D + 1), (b i).natDegree ≤ D) ∧
    ∀ q : Polynomial ℝ, q.natDegree ≤ D →
      q = ∑ i ∈ Finset.range (D + 1), Polynomial.C (q.eval (node D i)) * b i := by
  have hinj : Set.InjOn (node D) (Finset.range (D + 1) : Set ℕ) := by
    intro i _ j _ h
    unfold node at h
    have h1 : (i : ℝ) = j := by
      rwa [div_left_inj₀ (by positivity)] at h
    exact_mod_cast h1
  refine ⟨Lagrange.basis (Finset.range (D + 1)) (node D), fun i hi => ?_, fun q hq => ?_⟩
  · exact Polynomial.natDegree_le_of_degree_le
      (by rw [Lagrange.degree_basis hinj hi]; simp)
  · have h := Lagrange.eq_interpolate (s := Finset.range (D + 1)) (v := node D) hinj (f := q) (by
      rw [Finset.card_range]
      exact (Polynomial.degree_le_of_natDegree_le hq).trans_lt (by exact_mod_cast Nat.lt_succ_self D))
    rwa [Lagrange.interpolate_apply] at h

lemma poly_quadratic (b : Polynomial ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ z, 0 ≤ z → z ≤ 1 → |b.eval z - b.coeff 0 - b.coeff 1 * z| ≤ C * z ^ 2 := by
  have e : ∀ z, b.eval z - b.coeff 0 - b.coeff 1 * z = (b.divX.divX).eval z * z ^ 2 := by
    intro z
    have h1 := congrArg (Polynomial.eval z) b.divX_mul_X_add
    have h2 := congrArg (Polynomial.eval z) b.divX.divX_mul_X_add
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.coeff_divX, zero_add] at h1 h2
    rw [← h1, ← h2]; ring
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    (f := fun z => (b.divX.divX).eval z) (Polynomial.continuous _).continuousOn
  refine ⟨|C|, abs_nonneg _, fun z h0 h1 => ?_⟩
  rw [e, abs_mul, abs_of_nonneg (sq_nonneg z)]
  exact mul_le_mul_of_nonneg_right ((hC z ⟨h0, h1⟩).trans (le_abs_self C)) (sq_nonneg z)

/-- Recover a polynomial on `[0, 1]` from two coefficients and its values at the nodes. -/
theorem exists_weights (D : ℕ) : ∃ (w : ℕ → ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
    (∀ i ∈ Finset.range (D + 1), ∀ z, 0 ≤ z → z ≤ 1 → |w i z| ≤ C * z ^ 2) ∧
    ∀ q : Polynomial ℝ, q.natDegree ≤ D → ∀ z, q.eval z = q.coeff 0 + q.coeff 1 * z
      + ∑ i ∈ Finset.range (D + 1), q.eval (node D i) * w i z := by
  obtain ⟨b, -, hb⟩ := exists_basis D
  choose C hC hCb using fun i => poly_quadratic (b i)
  refine ⟨fun i z => (b i).eval z - (b i).coeff 0 - (b i).coeff 1 * z,
    ∑ i ∈ Finset.range (D + 1), C i, Finset.sum_nonneg fun i _ => hC i, fun i hi z h0 h1 => ?_,
    fun q hq z => ?_⟩
  · refine (hCb i z h0 h1).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg z))
    exact Finset.single_le_sum (f := C) (fun i _ => hC i) hi
  · have h := hb q hq
    have e0 := congrArg (Polynomial.eval z) h
    have e1 := congrArg (fun q : Polynomial ℝ => q.coeff 0) h
    have e2 := congrArg (fun q : Polynomial ℝ => q.coeff 1) h
    simp only [Polynomial.eval_finsetSum, Polynomial.finsetSum_coeff, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.coeff_C_mul] at e0 e1 e2
    rw [e0, e1, e2, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- An integral of polynomials of degree at most `D` is one. -/
lemma poly_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} (D : ℕ) {f : α → ℝ → ℝ}
    (hf : ∀ x, ∃ q : Polynomial ℝ, q.natDegree ≤ D ∧ ∀ z, f x z = q.eval z)
    (hi : ∀ z, Integrable (fun x => f x z) μ) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ D ∧ ∀ z, ∫ x, f x z ∂μ = q.eval z := by
  obtain ⟨b, hbd, hb⟩ := exists_basis D
  refine ⟨∑ i ∈ Finset.range (D + 1), Polynomial.C (∫ x, f x (node D i) ∂μ) * b i,
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (Polynomial.natDegree_C_mul_le _ _).trans (hbd i hi), fun z => ?_⟩
  have h : ∀ x, f x z = ∑ i ∈ Finset.range (D + 1), f x (node D i) * (b i).eval z := by
    intro x
    obtain ⟨q, hq, hx⟩ := hf x
    have h1 := congrArg (Polynomial.eval z) (hb q hq)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, ← hx] at h1
    exact h1
  simp only [h, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [integral_finsetSum _ fun i _ => (hi _).mul_const _]
  exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _

/-- The linear coefficient of a polynomial from a quadratic error bound. -/
lemma linear_coeff_unique {a b K : ℝ}
    (h : ∀ z, 0 ≤ z → z ≤ 1 → |a * z - b * z| ≤ K * z ^ 2) : a = b := by
  by_contra hne
  have h0 : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hne)
  have hK : 0 ≤ K := by
    have := h 1 zero_le_one le_rfl
    have h1 := abs_nonneg (a * 1 - b * 1)
    linarith
  set z := min 1 (|a - b| / (2 * (K + 1))) with hz
  have hz0 : 0 < z := lt_min one_pos (by positivity)
  have h1 := h z hz0.le (min_le_left _ _)
  rw [← sub_mul, abs_mul, abs_of_pos hz0, pow_two, ← mul_assoc] at h1
  have h2 := le_of_mul_le_mul_right h1 hz0
  have h3 : K * z ≤ K * (|a - b| / (2 * (K + 1))) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hK
  have h4 : K * (|a - b| / (2 * (K + 1))) < |a - b| := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ### Gaussian shifts -/

section shift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma integrable_exp_norm (c : ℝ) : Integrable (fun x : E => Real.exp (c * ‖x‖)) (stdGaussian E) := by
  obtain ⟨C, hC, h⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  refine (h.const_mul (Real.exp (c ^ 2 / (4 * C)))).mono' (by fun_prop)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : 0 ≤ C * (‖x‖ - c / (2 * C)) ^ 2 := by positivity
  have h2 : C * (‖x‖ - c / (2 * C)) ^ 2 = c ^ 2 / (4 * C) + C * ‖x‖ ^ 2 - c * ‖x‖ := by
    field_simp; ring
  linarith

/-- The dominating function. -/
noncomputable def dom (q : ℕ) (x : E) : ℝ := (1 + ‖x‖) ^ (q + 2) * Real.exp (1 + ‖x‖)

lemma dom_nonneg (q : ℕ) (x : E) : 0 ≤ dom q x := by unfold dom; positivity

lemma integrable_dom (q : ℕ) : Integrable (dom q : E → ℝ) (stdGaussian E) := by
  have h := (integrable_exp_norm (E := E) 2).const_mul (((q + 2).factorial : ℝ) * Real.exp 2)
  refine h.mono' ?_ (Eventually.of_forall fun x => ?_)
  · have : Continuous (dom q : E → ℝ) := by unfold dom; fun_prop
    exact this.aestronglyMeasurable
  rw [Real.norm_of_nonneg (dom_nonneg _ _), dom]
  have h1 := Real.pow_div_factorial_le_exp (1 + ‖x‖) (by positivity) (q + 2)
  rw [div_le_iff₀ (by positivity)] at h1
  calc (1 + ‖x‖) ^ (q + 2) * Real.exp (1 + ‖x‖)
      ≤ (Real.exp (1 + ‖x‖) * (q + 2).factorial) * Real.exp (1 + ‖x‖) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (q + 2).factorial * (Real.exp (1 + ‖x‖) * Real.exp (1 + ‖x‖)) := by ring
    _ = (q + 2).factorial * Real.exp 2 * Real.exp (2 * ‖x‖) := by
        rw [← Real.exp_add, mul_assoc, ← Real.exp_add]; ring_nf

lemma pow_le_dom {j q : ℕ} (hj : j ≤ q + 2) (x : E) : (1 + ‖x‖) ^ j ≤ dom q x := by
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by have := norm_nonneg x; linarith
  calc (1 + ‖x‖) ^ j ≤ (1 + ‖x‖) ^ (q + 2) := pow_le_pow_right₀ h1 hj
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))

lemma qmp_shift (a : E) :
    QuasiMeasurePreserving (fun x => a + x) (stdGaussian E) (stdGaussian E) :=
  ⟨by fun_prop, by rw [map_shift]; exact withDensity_absolutelyContinuous _ _⟩

lemma integral_shift' (a : E) {f : E → ℝ} (hf : AEStronglyMeasurable f (stdGaussian E)) :
    ∫ x, f (a + x) ∂(stdGaussian E) = ∫ x, tilt a x * f x ∂(stdGaussian E) := by
  have h1 := hf.ae_eq_mk
  have h2 := (qmp_shift a).ae_eq_comp h1
  calc ∫ x, f (a + x) ∂(stdGaussian E) = ∫ x, hf.mk f (a + x) ∂(stdGaussian E) :=
        integral_congr_ae h2
    _ = ∫ x, tilt a x * hf.mk f x ∂(stdGaussian E) :=
        integral_shift a hf.stronglyMeasurable_mk.measurable
    _ = _ := integral_congr_ae (h1.mono fun x hx => by simp only [hx])

lemma exp_taylor (u : ℝ) : |Real.exp u - 1 - u| ≤ u ^ 2 * Real.exp |u| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (u : ℂ) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial, pow_one,
    zero_add, Nat.cast_one, div_one, mul_one] at h
  have e : Complex.exp (u : ℂ) - (1 + (u : ℂ)) = ((Real.exp u - 1 - u : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  exact h

lemma tilt_taylor {a : E} (ha : ‖a‖ ≤ 1) (x : E) :
    |tilt a x - 1 - ⟪a, x⟫| ≤ 2 * ‖a‖ ^ 2 * ((1 + ‖x‖) ^ 2 * Real.exp (1 + ‖x‖)) := by
  set u := ⟪a, x⟫ - ‖a‖ ^ 2 / 2 with hu
  have hx := norm_nonneg x
  have ha0 := norm_nonneg a
  have hin := abs_real_inner_le_norm a x
  have h1 : |u| ≤ ‖a‖ * (1 + ‖x‖) := by
    rw [abs_le] at hin ⊢
    constructor <;> nlinarith
  have h2 : |u| ≤ 1 + ‖x‖ := h1.trans (mul_le_of_le_one_left (by positivity) ha)
  have h3 := exp_taylor u
  have h4 : u ^ 2 * Real.exp |u| ≤ ‖a‖ ^ 2 * ((1 + ‖x‖) ^ 2 * Real.exp (1 + ‖x‖)) := by
    rw [← sq_abs u, ← mul_assoc, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 2) (Real.exp_le_exp.2 h2)
      (Real.exp_pos _).le (by positivity)
  have h5 : ‖a‖ ^ 2 / 2 ≤ ‖a‖ ^ 2 * ((1 + ‖x‖) ^ 2 * Real.exp (1 + ‖x‖)) := by
    have h6 : (1 : ℝ) ≤ (1 + ‖x‖) ^ 2 * Real.exp (1 + ‖x‖) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (Real.one_le_exp (by positivity))
    have := mul_le_mul_of_nonneg_left h6 (sq_nonneg ‖a‖)
    have := sq_nonneg ‖a‖
    linarith
  have e : tilt a x - 1 - ⟪a, x⟫ = (Real.exp u - 1 - u) - ‖a‖ ^ 2 / 2 := by rw [tilt, hu]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ ‖a‖ ^ 2 / 2)]
  linarith

variable {g : E → ℝ} {A : ℝ} {q : ℕ}

lemma integrable_of_pow (hg : AEStronglyMeasurable g (stdGaussian E))
    (hb : ∀ x, |g x| ≤ A * (1 + ‖x‖) ^ q) : Integrable g (stdGaussian E) := by
  have hA : 0 ≤ A := by simpa using (abs_nonneg _).trans (hb 0)
  refine ((integrable_dom q).const_mul A).mono' hg (Eventually.of_forall fun x => ?_)
  exact (hb x).trans (mul_le_mul_of_nonneg_left (pow_le_dom (by omega) x) hA)

lemma shift_bound (hA : 0 ≤ A) (hb : ∀ x, |g x| ≤ A * (1 + ‖x‖) ^ q) (a x : E) :
    |g (a + x)| ≤ A * (1 + ‖a‖) ^ q * (1 + ‖x‖) ^ q := by
  refine (hb _).trans ?_
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ q) hA
  have := norm_add_le a x
  have := mul_nonneg (norm_nonneg a) (norm_nonneg x)
  linarith

lemma integrable_shift_of_pow (hg : AEStronglyMeasurable g (stdGaussian E))
    (hb : ∀ x, |g x| ≤ A * (1 + ‖x‖) ^ q) (a : E) :
    Integrable (fun x => g (a + x)) (stdGaussian E) := by
  have hA : 0 ≤ A := by simpa using (abs_nonneg _).trans (hb 0)
  exact integrable_of_pow (hg.comp_quasiMeasurePreserving (qmp_shift a)) (shift_bound hA hb a)

lemma integrable_mul_inner (hg : AEStronglyMeasurable g (stdGaussian E))
    (hb : ∀ x, |g x| ≤ A * (1 + ‖x‖) ^ q) (a : E) :
    Integrable (fun x => g x * ⟪a, x⟫) (stdGaussian E) ∧
      ∀ x, |g x * ⟪a, x⟫| ≤ A * ‖a‖ * (1 + ‖x‖) ^ (q + 1) := by
  have hA : 0 ≤ A := by simpa using (abs_nonneg _).trans (hb 0)
  have h : ∀ x, |g x * ⟪a, x⟫| ≤ A * ‖a‖ * (1 + ‖x‖) ^ (q + 1) := fun x => by
    rw [abs_mul]
    calc |g x| * |⟪a, x⟫| ≤ (A * (1 + ‖x‖) ^ q) * (‖a‖ * (1 + ‖x‖)) :=
          mul_le_mul (hb x) ((abs_real_inner_le_norm a x).trans
            (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg a))) (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  exact ⟨integrable_of_pow (hg.mul (by fun_prop)) h, h⟩

/-- The constant of the expansion in the shift. -/
noncomputable def shiftC (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (q : ℕ) : ℝ :=
  3 * ∫ x, dom q x ∂(stdGaussian E)

lemma shiftC_nonneg (q : ℕ) : 0 ≤ shiftC E q :=
  mul_nonneg (by norm_num) (integral_nonneg fun x => dom_nonneg q x)

lemma abs_integral_le_pow {f : E → ℝ} {B : ℝ} {j : ℕ} (hj : j ≤ q + 2)
    (hb : ∀ x, |f x| ≤ B * (1 + ‖x‖) ^ j) :
    |∫ x, f x ∂(stdGaussian E)| ≤ B * ∫ x, dom q x ∂(stdGaussian E) := by
  have hB : 0 ≤ B := by simpa using (abs_nonneg _).trans (hb 0)
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_dom q).const_mul B)
    (Eventually.of_forall fun x => ?_)
  exact (hb x).trans (mul_le_mul_of_nonneg_left (pow_le_dom hj x) hB)

/-- **First-order expansion of `E g(a + G)` in the shift.** -/
theorem shift_taylor (hg : AEStronglyMeasurable g (stdGaussian E))
    (hb : ∀ x, |g x| ≤ A * (1 + ‖x‖) ^ q) (a : E) :
    |∫ x, g (a + x) ∂(stdGaussian E) - ∫ x, g x ∂(stdGaussian E)
        - ∫ x, g x * ⟪a, x⟫ ∂(stdGaussian E)|
      ≤ shiftC E q * A * ‖a‖ ^ 2 * (1 + ‖a‖) ^ q := by
  have hA : 0 ≤ A := by simpa using (abs_nonneg _).trans (hb 0)
  have ha0 := norm_nonneg a
  have hgi := integrable_of_pow hg hb
  obtain ⟨hin, hinb⟩ := integrable_mul_inner hg hb a
  set I := ∫ x, dom q x ∂(stdGaussian E) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => dom_nonneg q x
  have hone : (1 : ℝ) ≤ (1 + ‖a‖) ^ q := one_le_pow₀ (by linarith)
  rw [shiftC, ← hI]
  by_cases ha : ‖a‖ ≤ 1
  · have htm : Integrable (fun x => tilt a x * g x) (stdGaussian E) := by
      refine ((integrable_dom q).const_mul (2 * A)).mono'
        ((measurable_tilt a).aestronglyMeasurable.mul hg) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (tilt_pos a x), dom]
      have h1 : tilt a x ≤ Real.exp (1 + ‖x‖) := by
        refine Real.exp_le_exp.2 ?_
        have h2 := (abs_le.1 (abs_real_inner_le_norm a x)).2
        have h3 := mul_le_of_le_one_left (norm_nonneg x) ha
        nlinarith
      have h4 : (1 + ‖x‖) ^ q ≤ (1 + ‖x‖) ^ (q + 2) :=
        pow_le_pow_right₀ (by have := norm_nonneg x; linarith) (by omega)
      calc tilt a x * |g x| ≤ Real.exp (1 + ‖x‖) * (A * (1 + ‖x‖) ^ (q + 2)) :=
            mul_le_mul h1 ((hb x).trans (mul_le_mul_of_nonneg_left h4 hA)) (abs_nonneg _)
              (Real.exp_pos _).le
        _ = A * ((1 + ‖x‖) ^ (q + 2) * Real.exp (1 + ‖x‖)) := by ring
        _ ≤ 2 * A * ((1 + ‖x‖) ^ (q + 2) * Real.exp (1 + ‖x‖)) := by
            have : 0 ≤ A * ((1 + ‖x‖) ^ (q + 2) * Real.exp (1 + ‖x‖)) := by positivity
            linarith
    have htg : Integrable (fun x => tilt a x * g x - g x) (stdGaussian E) := htm.sub hgi
    rw [integral_shift' a hg, ← integral_sub htm hgi, ← integral_sub htg hin]
    have hpt : ∀ x, ‖tilt a x * g x - g x - g x * ⟪a, x⟫‖ ≤ (2 * ‖a‖ ^ 2 * A) * dom q x := by
      intro x
      have e : tilt a x * g x - g x - g x * ⟪a, x⟫ = (tilt a x - 1 - ⟪a, x⟫) * g x := by ring
      rw [e, Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul (tilt_taylor ha x) (hb x) (abs_nonneg _) (by positivity)).trans
        (le_of_eq ?_)
      rw [dom]; ring
    have h1 := norm_integral_le_of_norm_le ((integrable_dom q).const_mul (2 * ‖a‖ ^ 2 * A))
      (Eventually.of_forall hpt)
    rw [integral_const_mul, ← hI, Real.norm_eq_abs] at h1
    refine h1.trans ?_
    have h2 : 0 ≤ I * A * ‖a‖ ^ 2 := by positivity
    nlinarith
  · push Not at ha
    have h1 := abs_integral_le_pow (q := q) (by omega) (shift_bound hA hb a)
    have h2 := abs_integral_le_pow (q := q) (by omega) hb
    have h3 := abs_integral_le_pow (q := q) (by omega) hinb
    rw [← hI] at h1 h2 h3
    have h4 := abs_sub (∫ x, g (a + x) ∂(stdGaussian E) - ∫ x, g x ∂(stdGaussian E))
      (∫ x, g x * ⟪a, x⟫ ∂(stdGaussian E))
    have h5 := abs_sub (∫ x, g (a + x) ∂(stdGaussian E)) (∫ x, g x ∂(stdGaussian E))
    have hsq : ‖a‖ ≤ ‖a‖ ^ 2 := by nlinarith
    have hsq1 : 1 ≤ ‖a‖ ^ 2 := by nlinarith
    have hAI : 0 ≤ A * I := by positivity
    have t1 : A * (1 + ‖a‖) ^ q * I ≤ I * A * ‖a‖ ^ 2 * (1 + ‖a‖) ^ q := by
      have : 0 ≤ A * I * (1 + ‖a‖) ^ q := by positivity
      nlinarith
    have t2 : A * I ≤ I * A * ‖a‖ ^ 2 * (1 + ‖a‖) ^ q := by
      have : 1 ≤ ‖a‖ ^ 2 * (1 + ‖a‖) ^ q := one_le_mul_of_one_le_of_one_le hsq1 hone
      nlinarith
    have t3 : A * ‖a‖ * I ≤ I * A * ‖a‖ ^ 2 * (1 + ‖a‖) ^ q := by
      have : ‖a‖ ≤ ‖a‖ ^ 2 * (1 + ‖a‖) ^ q :=
        hsq.trans (le_mul_of_one_le_right (by positivity) hone)
      nlinarith
    linarith

/-- The bound of order one. -/
theorem shift_lipschitz (hg : AEStronglyMeasurable g (stdGaussian E))
    (hb : ∀ x, |g x| ≤ A * (1 + ‖x‖) ^ q) (a : E) :
    |∫ x, g (a + x) ∂(stdGaussian E) - ∫ x, g x ∂(stdGaussian E)|
      ≤ 2 * shiftC E q * A * ‖a‖ * (1 + ‖a‖) ^ (q + 1) := by
  have hA : 0 ≤ A := by simpa using (abs_nonneg _).trans (hb 0)
  have ha0 := norm_nonneg a
  have h1 := shift_taylor hg hb a
  have h2 := abs_integral_le_pow (q := q) (by omega) (integrable_mul_inner hg hb a).2
  have hC := shiftC_nonneg (E := E) q
  have h3 : ∫ x, dom q x ∂(stdGaussian E) ≤ shiftC E q := by
    have : 0 ≤ ∫ x, dom q x ∂(stdGaussian E) := integral_nonneg fun x => dom_nonneg q x
    rw [shiftC]; linarith
  have h4 : shiftC E q * A * ‖a‖ ^ 2 * (1 + ‖a‖) ^ q
      ≤ shiftC E q * A * ‖a‖ * (1 + ‖a‖) ^ (q + 1) := by
    have : 0 ≤ shiftC E q * A * ‖a‖ * (1 + ‖a‖) ^ q := by positivity
    calc shiftC E q * A * ‖a‖ ^ 2 * (1 + ‖a‖) ^ q
        = shiftC E q * A * ‖a‖ * (1 + ‖a‖) ^ q * ‖a‖ := by ring
      _ ≤ shiftC E q * A * ‖a‖ * (1 + ‖a‖) ^ q * (1 + ‖a‖) :=
          mul_le_mul_of_nonneg_left (by linarith) this
      _ = _ := by ring
  have h5 : A * ‖a‖ * ∫ x, dom q x ∂(stdGaussian E)
      ≤ shiftC E q * A * ‖a‖ * (1 + ‖a‖) ^ (q + 1) := by
    have h6 : (1 : ℝ) ≤ (1 + ‖a‖) ^ (q + 1) := one_le_pow₀ (by linarith)
    have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ A * ‖a‖)
    have h8 : 0 ≤ shiftC E q * A * ‖a‖ := by positivity
    nlinarith
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end shift

end JepaIsotropy
