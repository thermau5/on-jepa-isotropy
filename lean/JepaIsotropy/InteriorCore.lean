import JepaIsotropy.InteriorTools

/-!
# The averaged loss along a line of targets

`ell W Λ c u z = E ‖Λ (W(z u + G)) - c z Λ u‖²` is the averaged loss at the target `M + c z u`, where
`W` is the truncation error at the centre `M`.  If `W` is a polynomial `P` up to an error of
high order, `ell` is a polynomial in `z` up to an error whose second-order part is small
(`ell_interp`).
-/

namespace JepaIsotropy

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The averaged loss at the target `M + c z u`. -/
noncomputable def ell (W : E → E) (Λ : E →L[ℝ] E) (c : ℝ) (u : E) (z : ℝ) : ℝ :=
  ∫ x, ‖Λ (W (z • u + x)) - (c * z) • Λ u‖ ^ 2 ∂(stdGaussian E)

/-- The derivative of `ell` at `z = 0`, which is linear in `u`. -/
noncomputable def linL (W : E → E) (Λ : E →L[ℝ] E) (c : ℝ) (u : E) : ℝ :=
  ∫ x, (‖Λ (W x)‖ ^ 2 * ⟪u, x⟫ - 2 * c * ⟪Λ (W x), Λ u⟫) ∂(stdGaussian E)

/-- The interpolation functional applied to a polynomial with a quadratic error. -/
theorem functional_bound (D : ℕ) (hD : 1 ≤ D) : ∃ (w : ℕ → ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
    (∀ i ∈ Finset.range (D + 1), ∀ z, 0 ≤ z → z ≤ 1 → |w i z| ≤ C * z ^ 2) ∧
    (∀ q : Polynomial ℝ, q.natDegree ≤ D → ∀ z, q.eval z = q.coeff 0 + q.coeff 1 * z
      + ∑ i ∈ Finset.range (D + 1), q.eval (node D i) * w i z) ∧
    ∀ (φ r : ℝ → ℝ) (q : Polynomial ℝ) (α β K : ℝ), q.natDegree ≤ D → 0 ≤ K →
      (∀ z, 0 ≤ z → z ≤ 1 → φ z = q.eval z + r z) →
      (∀ z, 0 ≤ z → z ≤ 1 → |r z - α - β * z| ≤ K * z ^ 2) →
      ∀ z, 0 ≤ z → z ≤ 1 → |φ z - φ 0 - (q.coeff 1 + β) * z
        - ∑ i ∈ Finset.range (D + 1), φ (node D i) * w i z| ≤ C * K * z ^ 2 := by
  obtain ⟨w, C, hC, hw, hq⟩ := exists_weights D
  refine ⟨w, 1 + (D + 1) * C, by positivity, fun i hi z h0 h1 => ?_, hq, ?_⟩
  · refine (hw i hi z h0 h1).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg z))
    have : 0 ≤ (D : ℝ) * C := by positivity
    linarith
  intro φ r q α β K hqD hK hφ hr z h0 h1
  have hr0 : r 0 = α := by
    have := hr 0 le_rfl zero_le_one
    simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  -- the functional vanishes on the affine part
  have haff : ∑ i ∈ Finset.range (D + 1), (α + β * node D i) * w i z = 0 := by
    have hdeg : (Polynomial.C α + Polynomial.C β * Polynomial.X).natDegree ≤ D := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans hD
    have h := hq _ hdeg z
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_zero,
      Polynomial.coeff_X_zero, Polynomial.coeff_X_one, Polynomial.coeff_C_succ] at h
    linarith
  have hsum : ∑ i ∈ Finset.range (D + 1), φ (node D i) * w i z
      = ∑ i ∈ Finset.range (D + 1), q.eval (node D i) * w i z
        + ∑ i ∈ Finset.range (D + 1), (r (node D i) - α - β * node D i) * w i z := by
    rw [← add_zero (∑ i ∈ Finset.range (D + 1), q.eval (node D i) * w i z + _), ← haff,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨n0, n1⟩ := node_mem hi
    rw [hφ _ n0 n1]; ring
  have hpoly := hq q hqD z
  have hq0 : q.eval 0 = q.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero q).symm
  have e : φ z - φ 0 - (q.coeff 1 + β) * z - ∑ i ∈ Finset.range (D + 1), φ (node D i) * w i z
      = (r z - α - β * z)
        - ∑ i ∈ Finset.range (D + 1), (r (node D i) - α - β * node D i) * w i z := by
    rw [hsum, hφ z h0 h1, hφ 0 le_rfl zero_le_one, hq0, hr0]
    linarith
  rw [e]
  refine (abs_sub _ _).trans ?_
  have h2 : |∑ i ∈ Finset.range (D + 1), (r (node D i) - α - β * node D i) * w i z|
      ≤ ∑ _i ∈ Finset.range (D + 1), K * (C * z ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    obtain ⟨n0, n1⟩ := node_mem hi
    rw [abs_mul]
    refine mul_le_mul ((hr _ n0 n1).trans ?_) (hw i hi z h0 h1) (abs_nonneg _) hK
    exact mul_le_of_le_one_right hK (pow_le_one₀ n0 n1)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have h3 := hr z h0 h1
  push_cast at h2
  linarith

section quadratic

variable {g h : E → ℝ} {A B : ℝ} {q r : ℕ}

/-- The second-order error of `z ↦ E g(z u + G) - 2 c z E h(z u + G)`. -/
lemma quad_error (hg : AEStronglyMeasurable g (stdGaussian E))
    (hgb : ∀ x, |g x| ≤ A * (1 + ‖x‖) ^ q) (hh : AEStronglyMeasurable h (stdGaussian E))
    (hhb : ∀ x, |h x| ≤ B * (1 + ‖x‖) ^ r) {c : ℝ} (hc : 0 ≤ c) (u : E) {z : ℝ} (h0 : 0 ≤ z)
    (h1 : z ≤ 1) :
    |(∫ x, g (z • u + x) ∂(stdGaussian E) - 2 * c * z * ∫ x, h (z • u + x) ∂(stdGaussian E))
        - ∫ x, g x ∂(stdGaussian E)
        - (∫ x, g x * ⟪u, x⟫ ∂(stdGaussian E) - 2 * c * ∫ x, h x ∂(stdGaussian E)) * z|
      ≤ (shiftC E q * A * ‖u‖ ^ 2 * (1 + ‖u‖) ^ q
          + 4 * c * shiftC E r * B * ‖u‖ * (1 + ‖u‖) ^ (r + 1)) * z ^ 2 := by
  have hA : 0 ≤ A := by simpa using (abs_nonneg _).trans (hgb 0)
  have hB : 0 ≤ B := by simpa using (abs_nonneg _).trans (hhb 0)
  have hu := norm_nonneg u
  have hzu : ‖z • u‖ = z * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg h0]
  have hle : 1 + z * ‖u‖ ≤ 1 + ‖u‖ := by linarith [mul_le_of_le_one_left hu h1]
  have hzu0 : 0 ≤ z * ‖u‖ := mul_nonneg h0 hu
  have t1 := shift_taylor hg hgb (z • u)
  have t2 := shift_lipschitz hh hhb (z • u)
  have e1 : ∫ x, g x * ⟪z • u, x⟫ ∂(stdGaussian E) = z * ∫ x, g x * ⟪u, x⟫ ∂(stdGaussian E) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [inner_smul_left, RCLike.conj_to_real]; ring
  rw [e1, hzu] at t1
  rw [hzu] at t2
  have hC := shiftC_nonneg (E := E) q
  have hC' := shiftC_nonneg (E := E) r
  have t1' : shiftC E q * A * (z * ‖u‖) ^ 2 * (1 + z * ‖u‖) ^ q
      ≤ shiftC E q * A * ‖u‖ ^ 2 * (1 + ‖u‖) ^ q * z ^ 2 := by
    have := pow_le_pow_left₀ (by linarith) hle q
    calc _ ≤ shiftC E q * A * (z * ‖u‖) ^ 2 * (1 + ‖u‖) ^ q :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have t2' : 2 * shiftC E r * B * (z * ‖u‖) * (1 + z * ‖u‖) ^ (r + 1)
      ≤ 2 * shiftC E r * B * ‖u‖ * (1 + ‖u‖) ^ (r + 1) * z := by
    have := pow_le_pow_left₀ (by linarith) hle (r + 1)
    calc _ ≤ 2 * shiftC E r * B * (z * ‖u‖) * (1 + ‖u‖) ^ (r + 1) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  set G1 := ∫ x, g (z • u + x) ∂(stdGaussian E)
  set G0 := ∫ x, g x ∂(stdGaussian E)
  set H1 := ∫ x, h (z • u + x) ∂(stdGaussian E)
  set H0 := ∫ x, h x ∂(stdGaussian E)
  set L := ∫ x, g x * ⟪u, x⟫ ∂(stdGaussian E)
  have e : G1 - 2 * c * z * H1 - G0 - (L - 2 * c * H0) * z
      = (G1 - G0 - z * L) - 2 * c * z * (H1 - H0) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul (2 * c * z), abs_of_nonneg (by positivity : 0 ≤ 2 * c * z)]
  have t3 := mul_le_mul_of_nonneg_left (t2.trans t2') (by positivity : 0 ≤ 2 * c * z)
  have t4 := t1.trans t1'
  calc _ ≤ _ := add_le_add t4 t3
    _ = _ := by ring

end quadratic

/-! ### Expansion of the loss -/

section loss

variable {W P : E → E} {Λ : E →L[ℝ] E} {a b c ρ : ℝ} {q : ℕ}

lemma aesm_sq (hW : AEStronglyMeasurable W (stdGaussian E)) :
    AEStronglyMeasurable (fun x => ‖Λ (W x)‖ ^ 2) (stdGaussian E) :=
  (Λ.continuous.comp_aestronglyMeasurable hW).norm.pow 2

lemma aesm_inner (hW : AEStronglyMeasurable W (stdGaussian E)) (u : E) :
    AEStronglyMeasurable (fun x => ⟪Λ (W x), Λ u⟫) (stdGaussian E) :=
  (Λ.continuous.comp_aestronglyMeasurable hW).inner aestronglyMeasurable_const

lemma bound_sq (hΛ : ‖Λ‖ ≤ ρ) (hb : ∀ x, ‖W x‖ ≤ a * (1 + ‖x‖) ^ q) (x : E) :
    |‖Λ (W x)‖ ^ 2| ≤ ρ ^ 2 * a ^ 2 * (1 + ‖x‖) ^ (2 * q) := by
  have hρ := (norm_nonneg _).trans hΛ
  rw [abs_of_nonneg (by positivity)]
  calc ‖Λ (W x)‖ ^ 2 ≤ (ρ * (a * (1 + ‖x‖) ^ q)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((Λ.le_opNorm _).trans
          (mul_le_mul hΛ (hb x) (norm_nonneg _) hρ)) 2
    _ = _ := by rw [pow_mul']; ring

lemma bound_inner (hΛ : ‖Λ‖ ≤ ρ) (hb : ∀ x, ‖W x‖ ≤ a * (1 + ‖x‖) ^ q) (u x : E) :
    |⟪Λ (W x), Λ u⟫| ≤ ρ ^ 2 * a * ‖u‖ * (1 + ‖x‖) ^ q := by
  have hρ := (norm_nonneg _).trans hΛ
  calc _ ≤ ‖Λ (W x)‖ * ‖Λ u‖ := abs_real_inner_le_norm _ _
    _ ≤ (ρ * (a * (1 + ‖x‖) ^ q)) * (ρ * ‖u‖) :=
        mul_le_mul ((Λ.le_opNorm _).trans (mul_le_mul hΛ (hb x) (norm_nonneg _) hρ))
          ((Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_right hΛ (norm_nonneg _))) (norm_nonneg _)
          (mul_nonneg hρ ((norm_nonneg _).trans (hb x)))
    _ = _ := by ring

lemma sq_expand (y w : E) (s : ℝ) :
    ‖y - s • w‖ ^ 2 = ‖y‖ ^ 2 - 2 * s * ⟪y, w⟫ + s ^ 2 * ‖w‖ ^ 2 := by
  rw [@norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

lemma ell_integrable (hW : AEStronglyMeasurable W (stdGaussian E))
    (hb : ∀ x, ‖W x‖ ≤ a * (1 + ‖x‖) ^ q) (Λ : E →L[ℝ] E) (c : ℝ) (u : E) (z : ℝ) :
    Integrable (fun x => ‖Λ (W (z • u + x)) - (c * z) • Λ u‖ ^ 2) (stdGaussian E) := by
  simp only [sq_expand]
  have i1 := integrable_shift_of_pow (aesm_sq (Λ := Λ) hW) (bound_sq le_rfl hb) (z • u)
  have i2 := integrable_shift_of_pow (aesm_inner (Λ := Λ) hW u) (bound_inner le_rfl hb u) (z • u)
  exact (i1.sub (i2.const_mul _)).add (integrable_const _)

lemma ell_eq (hW : AEStronglyMeasurable W (stdGaussian E))
    (hb : ∀ x, ‖W x‖ ≤ a * (1 + ‖x‖) ^ q) (Λ : E →L[ℝ] E) (c : ℝ) (u : E) (z : ℝ) :
    ell W Λ c u z = (∫ x, ‖Λ (W (z • u + x))‖ ^ 2 ∂(stdGaussian E)
        - 2 * c * z * ∫ x, ⟪Λ (W (z • u + x)), Λ u⟫ ∂(stdGaussian E))
      + (c * z) ^ 2 * ‖Λ u‖ ^ 2 := by
  have i1 := integrable_shift_of_pow (aesm_sq (Λ := Λ) hW) (bound_sq le_rfl hb) (z • u)
  have i2 := (integrable_shift_of_pow (aesm_inner (Λ := Λ) hW u) (bound_inner le_rfl hb u)
    (z • u)).const_mul (2 * (c * z))
  unfold ell
  simp only [sq_expand]
  have i3 : Integrable (fun x => ‖Λ (W (z • u + x))‖ ^ 2 - 2 * (c * z) * ⟪Λ (W (z • u + x)), Λ u⟫)
      (stdGaussian E) := i1.sub i2
  rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul]
  simp [mul_assoc]

lemma linL_integrable (hW : AEStronglyMeasurable W (stdGaussian E))
    (hb : ∀ x, ‖W x‖ ≤ a * (1 + ‖x‖) ^ q) (Λ : E →L[ℝ] E) (c : ℝ) (u : E) :
    Integrable (fun x => ‖Λ (W x)‖ ^ 2 * ⟪u, x⟫ - 2 * c * ⟪Λ (W x), Λ u⟫) (stdGaussian E) :=
  (integrable_mul_inner (aesm_sq (Λ := Λ) hW) (bound_sq le_rfl hb) u).1.sub
    ((integrable_of_pow (aesm_inner (Λ := Λ) hW u) (bound_inner le_rfl hb u)).const_mul _)

lemma linL_eq (hW : AEStronglyMeasurable W (stdGaussian E))
    (hb : ∀ x, ‖W x‖ ≤ a * (1 + ‖x‖) ^ q) (Λ : E →L[ℝ] E) (c : ℝ) (u : E) :
    linL W Λ c u = ∫ x, ‖Λ (W x)‖ ^ 2 * ⟪u, x⟫ ∂(stdGaussian E)
      - 2 * c * ∫ x, ⟪Λ (W x), Λ u⟫ ∂(stdGaussian E) := by
  unfold linL
  rw [integral_sub (integrable_mul_inner (aesm_sq (Λ := Λ) hW) (bound_sq le_rfl hb) u).1
    ((integrable_of_pow (aesm_inner (Λ := Λ) hW u) (bound_inner le_rfl hb u)).const_mul _),
    integral_const_mul]

/-- `linL` is linear in the direction. -/
lemma linL_sum (hW : AEStronglyMeasurable W (stdGaussian E))
    (hb : ∀ x, ‖W x‖ ≤ a * (1 + ‖x‖) ^ q) (Λ : E →L[ℝ] E) (c : ℝ) {ι : Type*} (s : Finset ι)
    (y : ι → ℝ) (u : ι → E) :
    linL W Λ c (∑ i ∈ s, y i • u i) = ∑ i ∈ s, y i * linL W Λ c (u i) := by
  unfold linL
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (linL_integrable hW hb Λ c (u i)).const_mul (y i)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Crude first-order expansion of the loss in `z`. -/
lemma ell_crude (hW : AEStronglyMeasurable W (stdGaussian E)) (ha : 0 ≤ a)
    (hb : ∀ x, ‖W x‖ ≤ a * (1 + ‖x‖) ^ q) (Λ : E →L[ℝ] E) (hc : 0 ≤ c) (u : E) :
    ∃ K, 0 ≤ K ∧ ∀ z, 0 ≤ z → z ≤ 1 →
      |ell W Λ c u z - ell W Λ c u 0 - linL W Λ c u * z| ≤ K * z ^ 2 := by
  set K1 := shiftC E (2 * q) * (‖Λ‖ ^ 2 * a ^ 2) * ‖u‖ ^ 2 * (1 + ‖u‖) ^ (2 * q)
    + 4 * c * shiftC E q * (‖Λ‖ ^ 2 * a * ‖u‖) * ‖u‖ * (1 + ‖u‖) ^ (q + 1) with hK1
  have hs := shiftC_nonneg (E := E) (2 * q)
  have hs' := shiftC_nonneg (E := E) q
  refine ⟨K1 + c ^ 2 * ‖Λ u‖ ^ 2, by positivity, fun z h0 h1 => ?_⟩
  have h := quad_error (aesm_sq (Λ := Λ) hW) (bound_sq le_rfl hb) (aesm_inner (Λ := Λ) hW u)
    (bound_inner le_rfl hb u) hc u h0 h1
  rw [← hK1, ← linL_eq hW hb Λ c u] at h
  rw [ell_eq hW hb, ell_eq hW hb]
  simp only [zero_smul, zero_add, mul_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  have h2 : 0 ≤ (c * z) ^ 2 * ‖Λ u‖ ^ 2 := by positivity
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [h.1, h.2]

/-- The loss of a polynomial map is a polynomial in `z`. -/
lemma ell_poly (hP : Continuous P) (hb : ∀ x, ‖P x‖ ≤ a * (1 + ‖x‖) ^ 5)
    (hline : ∀ x u v, ∃ q : Polynomial ℝ, q.natDegree ≤ 5 ∧ ∀ s : ℝ, ⟪v, P (x + s • u)⟫ = q.eval s)
    (Λ : E →L[ℝ] E) (c : ℝ) (u : E) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ 10 ∧ ∀ z, ell P Λ c u z = q.eval z := by
  refine poly_integral 10 (fun x => ?_) fun z =>
    ell_integrable hP.aestronglyMeasurable hb Λ c u z
  set e := stdOrthonormalBasis ℝ E
  choose Q hQ hQe using fun i => hline x u (ContinuousLinearMap.adjoint Λ (e i))
  refine ⟨∑ i, (Q i - Polynomial.C (c * ⟪e i, Λ u⟫) * Polynomial.X) ^ 2,
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_, fun z => ?_⟩
  · refine Polynomial.natDegree_pow_le.trans ?_
    have h1 : (Q i - Polynomial.C (c * ⟪e i, Λ u⟫) * Polynomial.X).natDegree ≤ 5 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (hQ i) ?_)
      exact ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans (by norm_num)
    omega
  · rw [← e.sum_sq_norm_inner_right, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, ← hQe, ContinuousLinearMap.adjoint_inner_left, Real.norm_eq_abs, sq_abs,
      inner_sub_right, inner_smul_right, add_comm x]
    ring

/-- **The loss along a line, for a truncation error `W` close to a polynomial map `P`.** -/
theorem ell_interp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ (w : ℕ → ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ i ∈ Finset.range 11, ∀ z, 0 ≤ z → z ≤ 1 → |w i z| ≤ C * z ^ 2) ∧
      (∀ q : Polynomial ℝ, q.natDegree ≤ 10 → ∀ z, q.eval z = q.coeff 0 + q.coeff 1 * z
        + ∑ i ∈ Finset.range 11, q.eval (node 10 i) * w i z) ∧
      ∀ (W P : E → E) (Λ : E →L[ℝ] E) (a b c ρ : ℝ) (u : E),
        AEStronglyMeasurable W (stdGaussian E) → Continuous P → 0 ≤ b → b ≤ a → 0 ≤ c → ‖Λ‖ ≤ ρ →
        (∀ x, ‖P x‖ ≤ a * (1 + ‖x‖) ^ 5) → (∀ x, ‖W x - P x‖ ≤ b * (1 + ‖x‖) ^ 6) →
        (∀ x u v, ∃ q : Polynomial ℝ, q.natDegree ≤ 5 ∧ ∀ s : ℝ, ⟪v, P (x + s • u)⟫ = q.eval s) →
        ∀ z, 0 ≤ z → z ≤ 1 → |ell W Λ c u z - ell W Λ c u 0 - linL W Λ c u * z
            - ∑ i ∈ Finset.range 11, ell W Λ c u (node 10 i) * w i z|
          ≤ C * (ρ ^ 2 * b * (a + c) * (1 + ‖u‖) ^ 14) * z ^ 2 := by
  obtain ⟨w, C, hC, hw, hwp, hwf⟩ := functional_bound 10 (by norm_num)
  have hS := shiftC_nonneg (E := E) 12
  have hS' := shiftC_nonneg (E := E) 6
  refine ⟨w, C * (1 + 3 * shiftC E 12 + 4 * shiftC E 6), by positivity,
    fun i hi z h0 h1 => (hw i hi z h0 h1).trans ?_, hwp, ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg z)
    exact le_mul_of_one_le_right hC (by linarith)
  intro W P Λ a b c ρ u hW hP hb0 hba hc hΛ hPb hWP hline z h0 h1
  have ha0 : 0 ≤ a := hb0.trans hba
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hΛ
  have hu := norm_nonneg u
  have hone : ∀ x : E, (1 : ℝ) ≤ 1 + ‖x‖ := fun x => by have := norm_nonneg x; linarith
  have hPm : AEStronglyMeasurable P (stdGaussian E) := hP.aestronglyMeasurable
  have hP6 : ∀ x, ‖P x‖ ≤ a * (1 + ‖x‖) ^ 6 := fun x => (hPb x).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hone x) (by norm_num)) ha0)
  have hWb : ∀ x, ‖W x‖ ≤ (2 * a) * (1 + ‖x‖) ^ 6 := fun x => by
    have e : W x = (W x - P x) + P x := by abel
    rw [e]
    have h2 := mul_le_mul_of_nonneg_right hba (by positivity : 0 ≤ (1 + ‖x‖) ^ 6)
    linarith [norm_add_le (W x - P x) (P x), hWP x, hP6 x]
  -- the two error functions
  set g : E → ℝ := fun x => ‖Λ (W x)‖ ^ 2 - ‖Λ (P x)‖ ^ 2 with hg
  set h : E → ℝ := fun x => ⟪Λ (W x - P x), Λ u⟫ with hh
  have hgm : AEStronglyMeasurable g (stdGaussian E) := (aesm_sq hW).sub (aesm_sq hPm)
  have hhm : AEStronglyMeasurable h (stdGaussian E) := aesm_inner (hW.sub hPm) u
  have hhb : ∀ x, |h x| ≤ ρ ^ 2 * b * ‖u‖ * (1 + ‖x‖) ^ 6 :=
    bound_inner (W := fun x => W x - P x) hΛ hWP u
  have hgb : ∀ x, |g x| ≤ (3 * (ρ ^ 2 * a * b)) * (1 + ‖x‖) ^ 12 := by
    intro x
    have e : g x = ⟪Λ (W x - P x), Λ (W x + P x)⟫ := by
      rw [hg, map_sub, map_add, inner_sub_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (Λ (P x))]
      ring
    rw [e]
    have h3 : ‖W x + P x‖ ≤ (3 * a) * (1 + ‖x‖) ^ 6 := by
      linarith [norm_add_le (W x) (P x), hWb x, hP6 x]
    calc _ ≤ ‖Λ (W x - P x)‖ * ‖Λ (W x + P x)‖ := abs_real_inner_le_norm _ _
      _ ≤ (ρ * (b * (1 + ‖x‖) ^ 6)) * (ρ * ((3 * a) * (1 + ‖x‖) ^ 6)) :=
          mul_le_mul ((Λ.le_opNorm _).trans (mul_le_mul hΛ (hWP x) (norm_nonneg _) hρ))
            ((Λ.le_opNorm _).trans (mul_le_mul hΛ h3 (norm_nonneg _) hρ)) (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  set β := ∫ x, g x * ⟪u, x⟫ ∂(stdGaussian E) - 2 * c * ∫ x, h x ∂(stdGaussian E) with hβ
  obtain ⟨Q, hQ, hQe⟩ := ell_poly hP hPb hline Λ c u
  -- the linear coefficient of the polynomial part
  have hcoef : Q.coeff 1 = linL P Λ c u := by
    obtain ⟨K, -, hK⟩ := ell_crude hPm ha0 hPb Λ hc u
    obtain ⟨K', -, hK'⟩ := poly_quadratic Q
    refine linear_coeff_unique (K := K + K') fun z h0 h1 => ?_
    have a1 := hK z h0 h1
    have a2 := hK' z h0 h1
    rw [hQe, hQe, ← Polynomial.coeff_zero_eq_eval_zero] at a1
    rw [abs_le] at a1 a2 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have hlin : linL W Λ c u = Q.coeff 1 + β := by
    have i1 := (integrable_mul_inner (aesm_sq (Λ := Λ) hW) (bound_sq le_rfl hWb) u).1
    have i2 := (integrable_mul_inner (aesm_sq (Λ := Λ) hPm) (bound_sq le_rfl hPb) u).1
    have i3 := integrable_of_pow (aesm_inner (Λ := Λ) hW u) (bound_inner le_rfl hWb u)
    have i4 := integrable_of_pow (aesm_inner (Λ := Λ) hPm u) (bound_inner le_rfl hPb u)
    have e1 : ∫ x, g x * ⟪u, x⟫ ∂(stdGaussian E)
        = ∫ x, ‖Λ (W x)‖ ^ 2 * ⟪u, x⟫ ∂(stdGaussian E)
          - ∫ x, ‖Λ (P x)‖ ^ 2 * ⟪u, x⟫ ∂(stdGaussian E) := by
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hg]; ring)
    have e2 : ∫ x, h x ∂(stdGaussian E) = ∫ x, ⟪Λ (W x), Λ u⟫ ∂(stdGaussian E)
        - ∫ x, ⟪Λ (P x), Λ u⟫ ∂(stdGaussian E) := by
      rw [← integral_sub i3 i4]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        simp only [hh, map_sub, inner_sub_left])
    rw [hcoef, linL_eq hW hWb, linL_eq hPm hPb, hβ, e1, e2]
    ring
  -- the loss splits into the two parts
  have hsplit : ∀ z, ell W Λ c u z = Q.eval z + (∫ x, g (z • u + x) ∂(stdGaussian E)
      - 2 * c * z * ∫ x, h (z • u + x) ∂(stdGaussian E)) := by
    intro z
    have i1 := integrable_shift_of_pow (aesm_sq (Λ := Λ) hW) (bound_sq le_rfl hWb) (z • u)
    have i2 := integrable_shift_of_pow (aesm_sq (Λ := Λ) hPm) (bound_sq le_rfl hPb) (z • u)
    have i3 := integrable_shift_of_pow (aesm_inner (Λ := Λ) hW u) (bound_inner le_rfl hWb u) (z • u)
    have i4 := integrable_shift_of_pow (aesm_inner (Λ := Λ) hPm u) (bound_inner le_rfl hPb u)
      (z • u)
    have e1 : ∫ x, g (z • u + x) ∂(stdGaussian E)
        = ∫ x, ‖Λ (W (z • u + x))‖ ^ 2 ∂(stdGaussian E)
          - ∫ x, ‖Λ (P (z • u + x))‖ ^ 2 ∂(stdGaussian E) := (integral_sub i1 i2)
    have e2 : ∫ x, h (z • u + x) ∂(stdGaussian E)
        = ∫ x, ⟪Λ (W (z • u + x)), Λ u⟫ ∂(stdGaussian E)
          - ∫ x, ⟪Λ (P (z • u + x)), Λ u⟫ ∂(stdGaussian E) := by
      rw [← integral_sub i3 i4]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        simp only [hh, map_sub, inner_sub_left])
    rw [← hQe, ell_eq hW hWb, ell_eq hPm hPb, e1, e2]
    ring
  set K := shiftC E 12 * (3 * (ρ ^ 2 * a * b)) * ‖u‖ ^ 2 * (1 + ‖u‖) ^ 12
    + 4 * c * shiftC E 6 * (ρ ^ 2 * b * ‖u‖) * ‖u‖ * (1 + ‖u‖) ^ (6 + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  have hmain := hwf (ell W Λ c u) _ Q (∫ x, g x ∂(stdGaussian E)) β K hQ hK0
    (fun z _ _ => hsplit z) (fun z h0 h1 => quad_error hgm hgb hhm hhb hc u h0 h1) z h0 h1
  rw [hlin]
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg z))
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC
  -- compare the constants
  set T := ρ ^ 2 * b * (1 + ‖u‖) ^ 14 with hT
  have hT0 : 0 ≤ T := by positivity
  have hule : ‖u‖ ^ 2 ≤ (1 + ‖u‖) ^ 2 := pow_le_pow_left₀ hu (by linarith) 2
  have p1 : ρ ^ 2 * a * b * (‖u‖ ^ 2 * (1 + ‖u‖) ^ 12) ≤ T * a := by
    have := mul_le_mul_of_nonneg_right hule (by positivity : 0 ≤ (1 + ‖u‖) ^ 12)
    calc _ ≤ ρ ^ 2 * a * b * ((1 + ‖u‖) ^ 2 * (1 + ‖u‖) ^ 12) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by rw [hT]; ring
  have p2 : ρ ^ 2 * b * (‖u‖ ^ 2 * (1 + ‖u‖) ^ 7) ≤ T := by
    have h7 : (1 + ‖u‖) ^ 7 ≤ (1 + ‖u‖) ^ 12 := pow_le_pow_right₀ (hone u) (by norm_num)
    have := mul_le_mul hule h7 (by positivity) (by positivity)
    calc _ ≤ ρ ^ 2 * b * ((1 + ‖u‖) ^ 2 * (1 + ‖u‖) ^ 12) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by rw [hT]; ring
  have e1 : K = 3 * shiftC E 12 * (ρ ^ 2 * a * b * (‖u‖ ^ 2 * (1 + ‖u‖) ^ 12))
      + 4 * shiftC E 6 * c * (ρ ^ 2 * b * (‖u‖ ^ 2 * (1 + ‖u‖) ^ 7)) := by rw [hK]; ring
  have p3 := mul_le_mul_of_nonneg_left p1 (by positivity : 0 ≤ 3 * shiftC E 12)
  have p4 := mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ 4 * shiftC E 6 * c)
  have p5 : 0 ≤ T * (a + c) := by positivity
  have p6 : 0 ≤ 3 * shiftC E 12 * (T * c) := by positivity
  have p7 : 0 ≤ 4 * shiftC E 6 * (T * a) := by positivity
  have e2 : (1 + 3 * shiftC E 12 + 4 * shiftC E 6) * (ρ ^ 2 * b * (a + c) * (1 + ‖u‖) ^ 14)
      = T * (a + c) + 3 * shiftC E 12 * (T * a) + 3 * shiftC E 12 * (T * c)
        + 4 * shiftC E 6 * (T * a) + 4 * shiftC E 6 * c * T := by rw [hT]; ring
  rw [e1, e2]
  linarith

end loss

end JepaIsotropy
