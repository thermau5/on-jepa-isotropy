import JepaIsotropy.InverseGram

/-!
# Lemma C.2: moments of the sample Gram matrix and the second-order inverse moment

The moments of `‖Q_n‖`, the bound `E ‖Q_n - I‖⁴ = O(n⁻²)`, and the expansion (eq:iso_inv_second).
The compression `M₀ = Vᵀ Q_n V` has the law of a sample Gram matrix of size `d`, so every bound is
uniform in `V`.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder

variable {m p n : ℕ}

/-! ### Fourth moment of a centred sum -/

section fourth

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}

lemma sq_moment_le (h2 : Integrable (fun x => f x ^ 2) μ) (h4 : Integrable (fun x => f x ^ 4) μ) :
    (∫ x, f x ^ 2 ∂μ) ^ 2 ≤ ∫ x, f x ^ 4 ∂μ := by
  set a := ∫ x, f x ^ 2 ∂μ with ha
  have h0 : 0 ≤ ∫ x, (f x ^ 2 - a) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have e : ∀ x, (f x ^ 2 - a) ^ 2 = f x ^ 4 - (2 * a * f x ^ 2 - a ^ 2) := fun x => by ring
  have i1 : Integrable (fun x => 2 * a * f x ^ 2) μ := h2.const_mul _
  have i2 : Integrable (fun x => 2 * a * f x ^ 2 - a ^ 2) μ := i1.sub (integrable_const _)
  simp only [e] at h0
  rw [integral_sub h4 i2, integral_sub i1 (integrable_const _), integral_const_mul, ← ha] at h0
  simp only [integral_const, probReal_univ, one_smul] at h0
  nlinarith

/-- For independent copies of a centred `f`, `E (∑_k f(z_k))⁴ ≤ 3 n² E f⁴`. -/
lemma fourth_moment_sum (hf : ∀ j ≤ 4, Integrable (fun x => f x ^ j) μ) (h0 : ∫ x, f x ∂μ = 0)
    (n : ℕ) :
    (∀ j ≤ 4, Integrable (fun z : Fin n → X => (∑ k, f (z k)) ^ j) (Measure.pi fun _ => μ)) ∧
      ∫ z : Fin n → X, ∑ k, f (z k) ∂(Measure.pi fun _ => μ) = 0 ∧
      ∫ z : Fin n → X, (∑ k, f (z k)) ^ 2 ∂(Measure.pi fun _ => μ) = n * ∫ x, f x ^ 2 ∂μ ∧
      ∫ z : Fin n → X, (∑ k, f (z k)) ^ 4 ∂(Measure.pi fun _ => μ)
        ≤ 3 * n ^ 2 * ∫ x, f x ^ 4 ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨i, s1, s2, s4⟩ := ih
    set ν := Measure.pi fun _ : Fin n => μ
    set S : (Fin n → X) → ℝ := fun c => ∑ k, f (c k) with hS
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm
    have he : ∀ q, ∑ k, f (e q k) = f q.1 + S q.2 := by
      intro q
      rw [Fin.sum_univ_succAbove _ 0, insertNth_same]
      simp only [e, insertNth_succAbove, hS]
    have hprod : ∀ a ≤ 4, ∀ b ≤ 4, Integrable (fun q : X × (Fin n → X) => f q.1 ^ a * S q.2 ^ b)
        (μ.prod ν) := fun a ha b hb => (hf a ha).mul_prod (i b hb)
    have hval : ∀ a b : ℕ, ∫ q : X × (Fin n → X), f q.1 ^ a * S q.2 ^ b ∂(μ.prod ν)
        = (∫ x, f x ^ a ∂μ) * ∫ c, S c ^ b ∂ν := fun a b =>
      integral_prod_mul (fun x => f x ^ a) (fun c => S c ^ b)
    have hpow : ∀ j ≤ 4, Integrable (fun q : X × (Fin n → X) => (f q.1 + S q.2) ^ j)
        (μ.prod ν) := by
      intro j hj
      simp only [add_pow]
      refine integrable_finsetSum _ fun a ha => ?_
      have := Finset.mem_range.1 ha
      exact (hprod a (by omega) (j - a) (by omega)).mul_const _
    have hint : ∀ j : ℕ, ∫ z : Fin (n + 1) → X, (∑ k, f (z k)) ^ j ∂(Measure.pi fun _ => μ)
        = ∫ q, (f q.1 + S q.2) ^ j ∂(μ.prod ν) := by
      intro j
      have h := hmp.integral_comp e.measurableEmbedding
        (fun z : Fin (n + 1) → X => (∑ k, f (z k)) ^ j)
      simp only [he] at h
      exact h.symm
    have hsum : ∀ j ≤ 4, ∫ q, (f q.1 + S q.2) ^ j ∂(μ.prod ν)
        = ∑ a ∈ Finset.range (j + 1),
          (∫ x, f x ^ a ∂μ) * (∫ c, S c ^ (j - a) ∂ν) * (j.choose a) := by
      intro j hj
      simp only [add_pow]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_mul_const, hval]
      · intro a ha
        have := Finset.mem_range.1 ha
        exact (hprod a (by omega) (j - a) (by omega)).mul_const _
    have s2' : ∫ c, S c ^ 2 ∂ν = n * ∫ x, f x ^ 2 ∂μ := s2
    have s4' : ∫ c, S c ^ 4 ∂ν ≤ 3 * n ^ 2 * ∫ x, f x ^ 4 ∂μ := s4
    have s1' : ∫ c, S c ^ 1 ∂ν = 0 := by simpa only [pow_one] using s1
    have h0' : ∫ x, f x ^ 1 ∂μ = 0 := by simpa only [pow_one] using h0
    have z0 : ∫ x, f x ^ 0 ∂μ = 1 := by simp
    have z1 : ∫ c, S c ^ 0 ∂ν = 1 := by simp
    refine ⟨fun j hj => ?_, ?_, ?_, ?_⟩
    · refine (hmp.integrable_comp_emb e.measurableEmbedding).1 ?_
      simpa only [Function.comp_def, he] using hpow j hj
    · have h := hint 1
      rw [hsum 1 (by norm_num)] at h
      simp only [pow_one] at h
      rw [h]
      simp [Finset.sum_range_succ, h0, s1]
    · rw [hint, hsum 2 (by norm_num)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self, h0', z0, z1,
        show 2 - 0 = 2 from rfl, s2']
      push_cast
      norm_num
      ring
    · rw [hint, hsum 4 le_rfl]
      have h2 := sq_moment_le (hf 2 (by norm_num)) (hf 4 le_rfl)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self, h0', z0, z1,
        show 4 - 0 = 4 from rfl, show 4 - 2 = 2 from rfl, show 4 - 3 = 1 from rfl, s1', s2',
        show Nat.choose 4 0 = 1 from rfl, show Nat.choose 4 2 = 6 from rfl,
        show Nat.choose 4 4 = 1 from rfl]
      set b := ∫ x, f x ^ 4 ∂μ
      set a := ∫ x, f x ^ 2 ∂μ
      have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)
      push_cast
      nlinarith

end fourth

/-! ### Moments of `Q_n` -/

lemma integrable_norm_pow_stdGaussian (w : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin p) => ‖x‖ ^ w) (stdGaussian _) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  exact (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin p))) w (by simp)).integrable_norm_pow
    hw.ne'

lemma trace_gramOf (z : Fin n → EuclideanSpace ℝ (Fin p)) :
    (gramOf z).trace = (n : ℝ)⁻¹ * ∑ k, ‖z k‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, gramOf_apply, EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Lemma C.2, moments of `‖Q_n‖`.** They are bounded for every `n ≥ 1`. -/
theorem integral_norm_pow_le (p w : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 1,
    Integrable (fun z => ‖gramOf z‖ ^ w) (rows n p) ∧ ∫ z, ‖gramOf z‖ ^ w ∂(rows n p) ≤ C := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact ⟨1, zero_le_one, fun n _ => by simp⟩
  obtain ⟨w, rfl⟩ : ∃ q, w = q + 1 := ⟨w - 1, by omega⟩
  set B := ∫ x, (‖x‖ ^ 2) ^ (w + 1) ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) with hB
  refine ⟨B, integral_nonneg fun _ => by positivity, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : Integrable (fun x : EuclideanSpace ℝ (Fin p) => (‖x‖ ^ 2) ^ (w + 1))
      (stdGaussian _) := by
    simpa only [← pow_mul] using integrable_norm_pow_stdGaussian (p := p) (2 * (w + 1))
  have hk : ∀ k : Fin n, Integrable
      (fun z : Fin n → EuclideanSpace ℝ (Fin p) => (‖z k‖ ^ 2) ^ (w + 1)) (rows n p) := fun k =>
    (measurePreserving_eval (fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin p))) k
      ).integrable_comp_of_integrable hb
  have hkv : ∀ k : Fin n, ∫ z, (‖z k‖ ^ 2) ^ (w + 1) ∂(rows n p) = B := fun k =>
    integral_comp_eval (μ := fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin p)))
      (i := k) (f := fun x => (‖x‖ ^ 2) ^ (w + 1)) (by fun_prop)
  have hs : Integrable (fun z : Fin n → EuclideanSpace ℝ (Fin p) =>
      (n : ℝ)⁻¹ * ∑ k, (‖z k‖ ^ 2) ^ (w + 1)) (rows n p) :=
    (integrable_finsetSum _ fun k _ => hk k).const_mul _
  have hpt : ∀ z : Fin n → EuclideanSpace ℝ (Fin p),
      ‖gramOf z‖ ^ (w + 1) ≤ (n : ℝ)⁻¹ * ∑ k, (‖z k‖ ^ 2) ^ (w + 1) := by
    intro z
    have h1 := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun k => ‖z k‖ ^ 2)
      (fun _ _ => by positivity) w
    rw [Finset.card_univ, Fintype.card_fin] at h1
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_le_trace (gramOf_nonneg z)) _).trans ?_
    rw [trace_gramOf, mul_pow]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    rw [pow_succ, ← mul_assoc]
    congr 1
    rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ hn'.ne', one_pow, one_mul]
  have hi : Integrable (fun z => ‖gramOf z‖ ^ (w + 1)) (rows n p) := by
    refine hs.mono' (continuous_gramOf.norm.pow _).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt z
  refine ⟨hi, (integral_mono hi hs hpt).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, integral_finsetSum _ fun k _ => hk k, Finset.sum_congr rfl fun k _ => hkv k]
  simp [hn'.ne']

/-- The centred product of two coordinates. -/
noncomputable def coordDev (i j : Fin p) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  x i * x j - (1 : Matrix (Fin p) (Fin p) ℝ) i j

lemma abs_coordDev_le (i j : Fin p) (x : EuclideanSpace ℝ (Fin p)) :
    |coordDev i j x| ≤ ‖x‖ ^ 2 + 1 := by
  have h1 : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  have h2 : |x j| ≤ ‖x‖ := PiLp.norm_apply_le x j
  have h3 : |(1 : Matrix (Fin p) (Fin p) ℝ) i j| ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  refine (abs_sub _ _).trans (add_le_add ?_ h3)
  rw [abs_mul, sq]
  exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)

lemma integrable_coordDev_pow (i j : Fin p) (l : ℕ) :
    Integrable (fun x => coordDev i j x ^ l) (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
  have h : Integrable (fun x : EuclideanSpace ℝ (Fin p) => (‖x‖ ^ 2 + 1) ^ l) (stdGaussian _) := by
    simp only [add_pow, one_pow, mul_one, ← pow_mul]
    exact integrable_finsetSum _ fun a _ => (integrable_norm_pow_stdGaussian _).mul_const _
  refine h.mono' (by unfold coordDev; fun_prop) (Eventually.of_forall fun x => ?_)
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_coordDev_le i j x) l

lemma gramOf_sub_one_apply (hn : 0 < n) (z : Fin n → EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    (gramOf z - 1) i j = (n : ℝ)⁻¹ * ∑ k, coordDev i j (z k) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [Matrix.sub_apply, gramOf_apply, ← Finset.mul_sum]
  simp only [coordDev, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma norm_pow_four_le (A : Matrix (Fin p) (Fin p) ℝ) :
    ‖A‖ ^ 4 ≤ (p : ℝ) ^ 2 * ∑ q : Fin p × Fin p, A q.1 q.2 ^ 4 := by
  have h1 := pow_le_pow_left₀ (sq_nonneg _) (opNorm_sq_le_frobSq A) 2
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun q : Fin p × Fin p => A q.1 q.2 ^ 2)
  rw [frobSq, ← Fintype.sum_prod_type (f := fun q : Fin p × Fin p => A q.1 q.2 ^ 2)] at h1
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← pow_mul] at h1 h2
  push_cast at h2
  rw [← sq] at h2
  exact h1.trans h2

/-- **Lemma C.2, deviation of `Q_n`.** `E ‖Q_n - I‖⁴ ≤ C / n²` for every `n ≥ 1`. -/
theorem integral_norm_sub_one_pow_le (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 1,
    Integrable (fun z => ‖gramOf z - 1‖ ^ 4) (rows n p) ∧
      ∫ z, ‖gramOf z - 1‖ ^ 4 ∂(rows n p) ≤ C / n ^ 2 := by
  set b : Fin p × Fin p → ℝ := fun q =>
    ∫ x, coordDev q.1 q.2 x ^ 4 ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) with hb
  have hb0 : ∀ q, 0 ≤ b q := fun q => integral_nonneg fun _ => by positivity
  refine ⟨(p : ℝ) ^ 2 * ∑ q, 3 * b q,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => mul_nonneg (by norm_num) (hb0 q)),
    fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmean : ∀ i j : Fin p, ∫ x, coordDev i j x ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) = 0 := by
    intro i j
    unfold coordDev
    rw [integral_sub ((memLp_coord_mul i j).integrable one_le_two) (integrable_const _),
      integral_coord_mul]
    simp
  have hq : ∀ q : Fin p × Fin p, Integrable
      (fun z : Fin n → EuclideanSpace ℝ (Fin p) => (gramOf z - 1) q.1 q.2 ^ 4) (rows n p) ∧
      ∫ z, (gramOf z - 1) q.1 q.2 ^ 4 ∂(rows n p) ≤ 3 * b q / n ^ 2 := by
    intro q
    obtain ⟨h1, -, -, h4⟩ := fourth_moment_sum (f := coordDev q.1 q.2)
      (fun l _ => integrable_coordDev_pow q.1 q.2 l) (hmean q.1 q.2) n
    simp only [gramOf_sub_one_apply (by omega : 0 < n), mul_pow]
    refine ⟨(h1 4 le_rfl).const_mul _, ?_⟩
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
    rw [hb]
    field_simp
  have hs : Integrable (fun z : Fin n → EuclideanSpace ℝ (Fin p) =>
      (p : ℝ) ^ 2 * ∑ q : Fin p × Fin p, (gramOf z - 1) q.1 q.2 ^ 4) (rows n p) :=
    (integrable_finsetSum _ fun q _ => (hq q).1).const_mul _
  have hi : Integrable (fun z => ‖gramOf z - 1‖ ^ 4) (rows n p) := by
    refine hs.mono' ((continuous_gramOf.sub continuous_const).norm.pow _).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact norm_pow_four_le _
  refine ⟨hi, (integral_mono hi hs fun z => norm_pow_four_le _).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun q _ => (hq q).1, mul_div_assoc, Finset.sum_div]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => (hq q).2) (by positivity)

/-! ### The second-order inverse moment -/

/-- `E ‖Q_n⁻¹ - I‖² = O(n⁻¹)`. -/
theorem integral_norm_inv_sub_one_sq_le (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ p + 9,
    Integrable (fun z => ‖(gramOf z)⁻¹ - 1‖ ^ 2) (rows n p) ∧
      ∫ z, ‖(gramOf z)⁻¹ - 1‖ ^ 2 ∂(rows n p) ≤ C / n := by
  obtain ⟨C₁, hC₁, h₁⟩ := integral_norm_inv_pow_bdd p 4
  obtain ⟨C₂, hC₂, h₂⟩ := integral_norm_sub_one_pow_le p
  refine ⟨(C₁ + C₂) / 2, by positivity, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨i1, b1⟩ := h₁ n (by omega)
  obtain ⟨i2, b2⟩ := h₂ n (by omega)
  have hR : Integrable (fun z : Fin n → EuclideanSpace ℝ (Fin p) =>
      (2 * (n : ℝ))⁻¹ * ‖(gramOf z)⁻¹‖ ^ 4 + (n : ℝ) / 2 * ‖gramOf z - 1‖ ^ 4) (rows n p) :=
    (i1.const_mul _).add (i2.const_mul _)
  have hpt : ∀ᵐ z ∂(rows n p), ‖(gramOf z)⁻¹ - 1‖ ^ 2
      ≤ (2 * (n : ℝ))⁻¹ * ‖(gramOf z)⁻¹‖ ^ 4 + (n : ℝ) / 2 * ‖gramOf z - 1‖ ^ 4 := by
    filter_upwards [ae_isUnit_gramOf (p := p) (n := n) (by omega)] with z hz
    set x := ‖(gramOf z)⁻¹‖
    set y := ‖gramOf z - 1‖
    have h1 : ‖(gramOf z)⁻¹ - 1‖ ≤ x * y := by
      have e : (gramOf z)⁻¹ - 1 = (gramOf z)⁻¹ * (1 - gramOf z) := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.nonsing_inv_mul _ hz]
      rw [e]
      refine (Matrix.l2_opNorm_mul _ _).trans (le_of_eq ?_)
      rw [norm_sub_rev (1 : Matrix (Fin p) (Fin p) ℝ)]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    have h3 : 0 ≤ (2 * (n : ℝ))⁻¹ * (x ^ 2 - n * y ^ 2) ^ 2 := by positivity
    have h4 : (2 * (n : ℝ))⁻¹ * (x ^ 2 - n * y ^ 2) ^ 2
        = (2 * (n : ℝ))⁻¹ * x ^ 4 + (n : ℝ) / 2 * y ^ 4 - (x * y) ^ 2 := by field_simp; ring
    linarith
  have hm : Measurable fun z : Fin n → EuclideanSpace ℝ (Fin p) => ‖(gramOf z)⁻¹ - 1‖ ^ 2 := by
    have hc : Continuous fun A : Matrix (Fin p) (Fin p) ℝ => ‖A - 1‖ ^ 2 := by fun_prop
    exact hc.measurable.comp measurable_inv_gramOf'
  have hi : Integrable (fun z => ‖(gramOf z)⁻¹ - 1‖ ^ 2) (rows n p) := by
    refine hR.mono' hm.aestronglyMeasurable (hpt.mono fun z hz => ?_)
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨hi, (integral_mono_ae hi hR hpt).trans ?_⟩
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
  have h5 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ (2 * (n : ℝ))⁻¹)
  have h6 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ (n : ℝ) / 2)
  refine (add_le_add h5 h6).trans (le_of_eq ?_)
  field_simp

lemma abs_diag_le (A : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) : |A i i| ≤ ‖A‖ := by
  have h1 := nsq_mulVec_le A (Pi.single i 1)
  have h2 : nsq (Pi.single i (1 : ℝ) : Fin p → ℝ) = 1 := by
    simp [nsq, Pi.single_apply]
  rw [h2, mul_one] at h1
  have h3 : A i i ^ 2 ≤ nsq (A *ᵥ Pi.single i 1) := by
    have h := Finset.single_le_sum (f := fun j => (A *ᵥ Pi.single i 1) j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [nsq] using h
  exact abs_le_of_sq_le_sq (h3.trans h1) (norm_nonneg _)

lemma abs_trace_le (A : Matrix (Fin p) (Fin p) ℝ) : |A.trace| ≤ p * ‖A‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => abs_diag_le A i).trans (le_of_eq ?_)
  simp

/-- `E tr Q_n⁻¹ - p = p (p + 1) / (n - p - 1)`. -/
lemma integral_trace_dev {n : ℕ} (hn : 2 * p + 2 ≤ n) :
    0 ≤ (n : ℝ) * p / (n - p - 1) - p ∧ (n : ℝ) * p / (n - p - 1) - p ≤ 2 * p * (p + 1) / n := by
  have h1 : (2 : ℝ) * p + 2 ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have h2 : (0 : ℝ) < n - p - 1 := by linarith
  have h3 : (0 : ℝ) < n := by linarith
  have e : (n : ℝ) * p / (n - p - 1) - p = p * (p + 1) / (n - p - 1) := by
    field_simp; ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ h2 h3]
  have : (0 : ℝ) ≤ p * (p + 1) := by positivity
  nlinarith

/-- **Lemma C.2, second-order inverse moment.** With `M₀ = Vᵀ Q_n V` and `b = p - d`,
`E [b tr M₀⁻² + 2 (tr Q_n⁻¹ - tr M₀⁻¹) tr M₀⁻¹] = 3 b d + O(n⁻¹)`, uniformly in `V`. -/
theorem integral_second (p d : ℕ) : ∃ C : ℝ, ∃ n₀ : ℕ, 0 ≤ C ∧ ∀ n ≥ n₀,
    ∀ V : Matrix (Fin p) (Fin d) ℝ, Vᵀ * V = 1 →
      Integrable (fun z => ((p : ℝ) - d) * ((Vᵀ * gramOf z * V)⁻¹ * (Vᵀ * gramOf z * V)⁻¹).trace
        + 2 * (((gramOf z)⁻¹).trace - ((Vᵀ * gramOf z * V)⁻¹).trace)
          * ((Vᵀ * gramOf z * V)⁻¹).trace) (rows n p) ∧
      |∫ z, (((p : ℝ) - d) * ((Vᵀ * gramOf z * V)⁻¹ * (Vᵀ * gramOf z * V)⁻¹).trace
        + 2 * (((gramOf z)⁻¹).trace - ((Vᵀ * gramOf z * V)⁻¹).trace)
          * ((Vᵀ * gramOf z * V)⁻¹).trace) ∂(rows n p) - 3 * ((p : ℝ) - d) * d| ≤ C / n := by
  obtain ⟨C₁, hC₁, h₁⟩ := integral_norm_inv_sub_one_sq_le p
  obtain ⟨C₂, hC₂, h₂⟩ := integral_norm_inv_sub_one_sq_le d
  refine ⟨12 * p ^ 2 * (p + 1) + (4 * p ^ 2 * C₂ + p ^ 2 * C₁), 2 * p + 9, by positivity,
    fun n hn V hV => ?_⟩
  have hdp : d ≤ p := by
    have h1 : ((1 : Matrix (Fin d) (Fin d) ℝ)).rank ≤ V.rank := by
      rw [← hV]; exact Matrix.rank_mul_le_right _ _
    rw [Matrix.rank_one, Fintype.card_fin] at h1
    exact h1.trans (by simpa using Matrix.rank_le_card_height V)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hdp' : (d : ℝ) ≤ p := by exact_mod_cast hdp
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨i1, b1⟩ := h₁ n (by omega)
  -- the compression has the law of a smaller Gram matrix
  have hmV := measurable_mulRows (n := n) V
  have i2 : Integrable (fun z => ‖(Vᵀ * gramOf z * V)⁻¹ - 1‖ ^ 2) (rows n p) ∧
      ∫ z, ‖(Vᵀ * gramOf z * V)⁻¹ - 1‖ ^ 2 ∂(rows n p) ≤ C₂ / n := by
    obtain ⟨h3, h4⟩ := h₂ n (by omega)
    have hc : Continuous fun A : Matrix (Fin d) (Fin d) ℝ => ‖A - 1‖ ^ 2 := by fun_prop
    have hfm : Measurable fun z : Fin n → EuclideanSpace ℝ (Fin d) => ‖(gramOf z)⁻¹ - 1‖ ^ 2 :=
      hc.measurable.comp measurable_inv_gramOf'
    rw [← map_mulRows hV] at h3 h4
    rw [integral_map hmV.aemeasurable hfm.aestronglyMeasurable] at h4
    simp only [← gramOf_mulRows]
    exact ⟨(integrable_map_measure hfm.aestronglyMeasurable hmV.aemeasurable).1 h3, h4⟩
  obtain ⟨i2, b2⟩ := i2
  obtain ⟨t1, e1⟩ := integral_trace_inv (p := p) (n := n) (by omega)
  obtain ⟨t2, e2⟩ := integral_trace_inv_sub (n := n) hV (by omega)
  have hmQ : ∀ i j, Measurable fun z : Fin n → EuclideanSpace ℝ (Fin p) => (gramOf z)⁻¹ i j :=
    measurable_inv_gramOf
  have hmM : ∀ i j, Measurable fun z : Fin n → EuclideanSpace ℝ (Fin p) =>
      (Vᵀ * gramOf z * V)⁻¹ i j := by
    intro i j
    simp only [← gramOf_mulRows]
    exact (measurable_inv_gramOf i j).comp hmV
  set P : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ := fun z => ((gramOf z)⁻¹).trace - p with hP
  set D : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ := fun z => ((Vᵀ * gramOf z * V)⁻¹).trace - d
    with hD
  set T : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ := fun z =>
    (((Vᵀ * gramOf z * V)⁻¹ - 1) * ((Vᵀ * gramOf z * V)⁻¹ - 1)).trace with hT
  set L : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ := fun z => (4 * ((p : ℝ) - d) - 2 * d) * D z
    + 2 * d * P z with hL
  set R : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ := fun z => ((p : ℝ) - d) * T z
    + 2 * (P z - D z) * D z with hR
  have hsplit : ∀ z, ((p : ℝ) - d) * ((Vᵀ * gramOf z * V)⁻¹ * (Vᵀ * gramOf z * V)⁻¹).trace
        + 2 * (((gramOf z)⁻¹).trace - ((Vᵀ * gramOf z * V)⁻¹).trace)
          * ((Vᵀ * gramOf z * V)⁻¹).trace = 3 * ((p : ℝ) - d) * d + (L z + R z) := by
    intro z
    have h3 : T z = ((Vᵀ * gramOf z * V)⁻¹ * (Vᵀ * gramOf z * V)⁻¹).trace
        - 2 * ((Vᵀ * gramOf z * V)⁻¹).trace + d := by
      simp only [hT, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul,
        Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
      ring
    simp only [hL, hR, h3, hP, hD]
    ring
  have iP : Integrable P (rows n p) := t1.sub (integrable_const _)
  have iD : Integrable D (rows n p) := t2.sub (integrable_const _)
  have iL : Integrable L (rows n p) := (iD.const_mul _).add (iP.const_mul _)
  -- the quadratic part
  have hRb : ∀ z, |R z| ≤ 4 * (p : ℝ) ^ 2 * ‖(Vᵀ * gramOf z * V)⁻¹ - 1‖ ^ 2
      + (p : ℝ) ^ 2 * ‖(gramOf z)⁻¹ - 1‖ ^ 2 := by
    intro z
    set x := ‖(Vᵀ * gramOf z * V)⁻¹ - 1‖
    set y := ‖(gramOf z)⁻¹ - 1‖
    have hx : 0 ≤ x := norm_nonneg _
    have hy : 0 ≤ y := norm_nonneg _
    have hT1 : |T z| ≤ d * x ^ 2 := by
      refine (abs_trace_le _).trans (mul_le_mul_of_nonneg_left ?_ hd0)
      exact (Matrix.l2_opNorm_mul _ _).trans (le_of_eq (sq _).symm)
    have hD1 : D z ^ 2 ≤ (d * x) ^ 2 := by
      have h3 := abs_trace_le ((Vᵀ * gramOf z * V)⁻¹ - 1)
      rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin] at h3
      exact sq_le_sq.2 (by rwa [abs_of_nonneg (mul_nonneg hd0 hx)])
    have hP1 : P z ^ 2 ≤ (p * y) ^ 2 := by
      have h3 := abs_trace_le ((gramOf z)⁻¹ - 1)
      rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin] at h3
      exact sq_le_sq.2 (by rwa [abs_of_nonneg (mul_nonneg hp0 hy)])
    have hT2 : |((p : ℝ) - d) * T z| ≤ (p - d) * (d * x ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ p - d)]
      exact mul_le_mul_of_nonneg_left hT1 (by linarith)
    have hC : |2 * (P z - D z) * D z| ≤ P z ^ 2 + 3 * D z ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (P z - D z), sq_nonneg (P z + D z), sq_nonneg (D z)]
    have hd2 : (p - d) * (d * x ^ 2) + 3 * (d * x) ^ 2 ≤ 4 * (p : ℝ) ^ 2 * x ^ 2 := by
      have h5 : ((p : ℝ) - d) * d + 3 * d ^ 2 ≤ 4 * p ^ 2 := by nlinarith
      have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg x)
      nlinarith
    have h7 := abs_add_le (((p : ℝ) - d) * T z) (2 * (P z - D z) * D z)
    have h8 : (p * y) ^ 2 = (p : ℝ) ^ 2 * y ^ 2 := by ring
    change |((p : ℝ) - d) * T z + 2 * (P z - D z) * D z| ≤ _
    linarith
  have iB : Integrable (fun z => 4 * (p : ℝ) ^ 2 * ‖(Vᵀ * gramOf z * V)⁻¹ - 1‖ ^ 2
      + (p : ℝ) ^ 2 * ‖(gramOf z)⁻¹ - 1‖ ^ 2) (rows n p) := (i2.const_mul _).add (i1.const_mul _)
  have hPm : Measurable P := by
    simp only [hP, Matrix.trace, Matrix.diag_apply]
    exact (Finset.measurable_fun_sum _ fun i _ => hmQ i i).sub_const _
  have hDm : Measurable D := by
    simp only [hD, Matrix.trace, Matrix.diag_apply]
    exact (Finset.measurable_fun_sum _ fun i _ => hmM i i).sub_const _
  have hTm : Measurable T := by
    simp only [hT, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
    exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      ((hmM i j).sub_const _).mul ((hmM j i).sub_const _)
  have hRm : Measurable R := (hTm.const_mul _).add (((hPm.sub hDm).const_mul _).mul hDm)
  have iR : Integrable R (rows n p) :=
    iB.mono' hRm.aestronglyMeasurable (Eventually.of_forall hRb)
  have hRi : |∫ z, R z ∂(rows n p)| ≤ (4 * p ^ 2 * C₂ + p ^ 2 * C₁) / n := by
    refine abs_integral_le_integral_abs.trans ((integral_mono iR.abs iB hRb).trans ?_)
    rw [integral_add (i2.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul]
    have h3 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 4 * (p : ℝ) ^ 2)
    have h4 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ (p : ℝ) ^ 2)
    refine (add_le_add h3 h4).trans (le_of_eq ?_)
    ring
  -- the linear part
  have hLi : |∫ z, L z ∂(rows n p)| ≤ 12 * p ^ 2 * (p + 1) / n := by
    have eP : ∫ z, P z ∂(rows n p) = (n : ℝ) * p / (n - p - 1) - p := by
      simp only [hP]
      rw [integral_sub t1 (integrable_const _), e1]; simp
    have eD : ∫ z, D z ∂(rows n p) = (n : ℝ) * d / (n - d - 1) - d := by
      simp only [hD]
      rw [integral_sub t2 (integrable_const _), e2]; simp
    have eL : ∫ z, L z ∂(rows n p) = (4 * ((p : ℝ) - d) - 2 * d) * ∫ z, D z ∂(rows n p)
        + 2 * d * ∫ z, P z ∂(rows n p) := by
      simp only [hL]
      rw [integral_add (iD.const_mul _) (iP.const_mul _), integral_const_mul, integral_const_mul]
    obtain ⟨u1, u2⟩ := integral_trace_dev (p := p) (n := n) (by omega)
    obtain ⟨u3, u4⟩ := integral_trace_dev (p := d) (n := n) (by omega)
    rw [← eP] at u1 u2
    rw [← eD] at u3 u4
    set y := ∫ z, P z ∂(rows n p)
    set x := ∫ z, D z ∂(rows n p)
    have u5 : x ≤ 2 * p * (p + 1) / n := by
      refine u4.trans (div_le_div_of_nonneg_right ?_ hn'.le)
      nlinarith
    rw [eL]
    have h3 : |(4 * ((p : ℝ) - d) - 2 * d) * x| ≤ 4 * p * x := by
      rw [abs_mul, abs_of_nonneg u3]
      refine mul_le_mul_of_nonneg_right ?_ u3
      rw [abs_le]; constructor <;> linarith
    have h4 : |2 * d * y| ≤ 2 * p * y := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith) u1
    have h5 := mul_le_mul_of_nonneg_left u5 (by positivity : 0 ≤ 4 * (p : ℝ))
    have h6 := mul_le_mul_of_nonneg_left u2 (by positivity : 0 ≤ 2 * (p : ℝ))
    refine (abs_add_le _ _).trans ((add_le_add (h3.trans h5) (h4.trans h6)).trans (le_of_eq ?_))
    ring
  simp only [hsplit]
  refine ⟨(integrable_const _).add (iL.add iR), ?_⟩
  have iLR : Integrable (fun z => L z + R z) (rows n p) := iL.add iR
  rw [integral_add (integrable_const _) iLR, integral_add iL iR]
  simp only [integral_const, probReal_univ, one_smul, add_sub_cancel_left]
  rw [add_div]
  exact (abs_add_le _ _).trans (add_le_add hLi hRi)

end JepaIsotropy
