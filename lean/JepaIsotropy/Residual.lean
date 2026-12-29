import JepaIsotropy.LowRank

/-!
# The risk on the noise scale (Lemma C.5)

For `M` of rank at most `d` with `σ_d(M) ≤ L`,
`E ‖[M + G]_d - M‖_F² ≥ d (m + p - d) + δ_L`, with `δ_L > 0` depending only on `m, p, d, L`.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

lemma ofM_mem {m p r : ℕ} {A : Matrix (Fin m) (Fin p) ℝ} (h : A.rank ≤ r) :
    ofM A ∈ lowRank r := h

/-! ### The gain of the best rank-one fit over the fit to the first column -/

section gain

variable {a b : ℕ}

/-- The first column. -/
def col0 (x : Vec (a + 1) (b + 1)) : Fin (a + 1) → ℝ := fun i => x (i, 0)

open Classical in
/-- The unit vector along the first column. -/
noncomputable def dir (x : Vec (a + 1) (b + 1)) (i : Fin (a + 1)) : ℝ :=
  if col0 x = 0 then (Pi.single 0 1 : Fin (a + 1) → ℝ) i else (√(nsq (col0 x)))⁻¹ * x (i, 0)

/-- The component of column `j` along the first column. -/
noncomputable def along (x : Vec (a + 1) (b + 1)) (j : Fin (b + 1)) : ℝ :=
  ∑ i, dir x i * x (i, j)

/-- The energy captured by the projection onto the first column. -/
noncomputable def capt (x : Vec (a + 1) (b + 1)) : ℝ := ∑ j, along x j ^ 2

/-- The gain `Γ` of the best rank-one fit over the projection onto the first column. -/
noncomputable def gain (x : Vec (a + 1) (b + 1)) : ℝ :=
  ‖x‖ ^ 2 - capt x - Metric.infDist x (lowRank 1) ^ 2

lemma nsq_pos {k : ℕ} {u : Fin k → ℝ} (h : u ≠ 0) : 0 < nsq u := by
  refine lt_of_le_of_ne (nsq_nonneg u) fun h0 => h ?_
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (u i)).1 h0.symm i
    (Finset.mem_univ i)
  simpa using this

lemma sum_dir_sq (x : Vec (a + 1) (b + 1)) : ∑ i, dir x i ^ 2 = 1 := by
  by_cases h : col0 x = 0
  · simp [dir, h, Pi.single_apply]
  · have hp := nsq_pos h
    simp only [dir, h, ite_false, mul_pow, inv_pow, Real.sq_sqrt hp.le]
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hp.ne'

lemma along_zero_sq (x : Vec (a + 1) (b + 1)) : along x 0 ^ 2 = nsq (col0 x) := by
  by_cases h : col0 x = 0
  · have h1 : ∀ i, x (i, 0) = 0 := fun i => congrFun h i
    simp [along, h1, h, nsq]
  · have hp := nsq_pos h
    have h1 : along x 0 = (√(nsq (col0 x)))⁻¹ * nsq (col0 x) := by
      simp only [along, dir, h, ite_false, nsq, Finset.mul_sum, col0]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, mul_pow, inv_pow, Real.sq_sqrt hp.le]
    field_simp

lemma infDist_sq_le (x : Vec (a + 1) (b + 1)) :
    Metric.infDist x (lowRank 1) ^ 2 ≤ ‖x‖ ^ 2 - capt x := by
  obtain ⟨z, hz⟩ : ∃ z : Vec (a + 1) (b + 1), z = ofM (Matrix.vecMulVec (dir x) (along x)) :=
    ⟨_, rfl⟩
  have hmem : z ∈ lowRank 1 := hz ▸ ofM_mem (Matrix.rank_vecMulVec_le _ _)
  have h1 : Metric.infDist x (lowRank 1) ≤ ‖x - z‖ := by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x) hmem
  refine (pow_le_pow_left₀ Metric.infDist_nonneg h1 2).trans (le_of_eq ?_)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type_right,
    Fintype.sum_prod_type_right, capt, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ i, (x - z) (i, j) ^ 2
      = x (i, j) ^ 2 - 2 * along x j * (dir x i * x (i, j)) + along x j ^ 2 * dir x i ^ 2 := by
    intro i
    simp only [hz, PiLp.sub_apply, ofM_apply, Matrix.vecMulVec_apply]
    ring
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_dir_sq]
  change _ - 2 * along x j * along x j + _ = _
  ring

lemma gain_nonneg (x : Vec (a + 1) (b + 1)) : 0 ≤ gain x := by
  have := infDist_sq_le x
  rw [gain]; linarith

lemma capt_nonneg (x : Vec (a + 1) (b + 1)) : 0 ≤ capt x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma capt_le (x : Vec (a + 1) (b + 1)) : capt x ≤ ‖x‖ ^ 2 := by
  have := infDist_sq_le x
  have := sq_nonneg (Metric.infDist x (lowRank 1))
  linarith

lemma infDist_neg {m p r : ℕ} (x : Vec m p) :
    Metric.infDist (-x) (lowRank r) = Metric.infDist x (lowRank r) := by
  have key : ∀ x : Vec m p, Metric.infDist (-x) (lowRank r) ≤ Metric.infDist x (lowRank r) := by
    intro x
    obtain ⟨y, hy⟩ := exists_best r x
    have hm : -y ∈ lowRank r := by simpa using lowRank_smul (-1) y hy.1
    rw [hy.infDist]
    have h := Metric.infDist_le_dist_of_mem (x := -x) hm
    rwa [dist_eq_norm, neg_sub_neg, norm_sub_rev] at h
  exact le_antisymm (key x) (by simpa using key (-x))

lemma gain_neg (x : Vec (a + 1) (b + 1)) : gain (-x) = gain x := by
  have h : ∀ j, along (-x) j ^ 2 = along x j ^ 2 := by
    intro j
    by_cases h : col0 x = 0
    · have h' : col0 (-x) = 0 := by
        funext i
        have := congrFun h i
        simpa [col0] using this
      have e : along (-x) j = -along x j := by
        simp [along, dir, h, h']
      rw [e, neg_sq]
    · have h' : col0 (-x) ≠ 0 := by
        intro h0
        refine h (funext fun i => ?_)
        have := congrFun h0 i
        simpa [col0] using this
      have hn : nsq (col0 (-x)) = nsq (col0 x) := by simp [nsq, col0]
      have e : along (-x) j = along x j := by
        simp [along, dir, h, h', hn]
      rw [e]
  simp only [gain, capt, h, norm_neg, infDist_neg]

lemma measurable_dir (i : Fin (a + 1)) :
    Measurable fun x : Vec (a + 1) (b + 1) => dir x i := by
  have hc : ∀ i, Measurable fun x : Vec (a + 1) (b + 1) => x (i, 0) := fun i => by fun_prop
  have hs : MeasurableSet {x : Vec (a + 1) (b + 1) | col0 x = 0} := by
    have e : {x : Vec (a + 1) (b + 1) | col0 x = 0} = ⋂ i, {x | x (i, 0) = 0} := by
      ext x; simp [funext_iff, col0]
    rw [e]
    exact MeasurableSet.iInter fun i => hc i (measurableSet_singleton 0)
  have hn : Measurable fun x : Vec (a + 1) (b + 1) => nsq (col0 x) := by
    unfold nsq col0
    exact Finset.measurable_sum _ fun i _ => (hc i).pow_const 2
  unfold dir
  exact Measurable.ite hs measurable_const (hn.sqrt.inv.mul (hc i))

lemma measurable_along (j : Fin (b + 1)) :
    Measurable fun x : Vec (a + 1) (b + 1) => along x j := by
  unfold along
  exact Finset.measurable_sum _ fun i _ => (measurable_dir i).mul (by fun_prop)

lemma measurable_capt : Measurable (capt : Vec (a + 1) (b + 1) → ℝ) := by
  unfold capt
  exact Finset.measurable_sum _ fun j _ => (measurable_along j).pow_const 2

lemma measurable_infDist_sq {m p r : ℕ} :
    Measurable fun x : Vec m p => Metric.infDist x (lowRank r) ^ 2 :=
  ((Metric.continuous_infDist_pt _).measurable).pow_const 2

lemma measurable_gain : Measurable (gain : Vec (a + 1) (b + 1) → ℝ) := by
  unfold gain
  exact ((by fun_prop : Measurable fun x : Vec (a + 1) (b + 1) => ‖x‖ ^ 2).sub
    measurable_capt).sub measurable_infDist_sq

lemma gain_le (x : Vec (a + 1) (b + 1)) : gain x ≤ ‖x‖ ^ 2 := by
  have := capt_nonneg x
  have := sq_nonneg (Metric.infDist x (lowRank 1))
  rw [gain]; linarith

end gain

/-! ### Integrals of quadratically bounded functions -/

section integrals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma integrable_quad_shift {f : E → ℝ} (hf : Measurable f) (h : ∀ x, |f x| ≤ ‖x‖ ^ 2) (a : E) :
    Integrable (fun x => f (a + x)) (stdGaussian E) := by
  refine integrable_of_quadratic (hf.comp (by fun_prop)) (2 * (‖a‖ ^ 2 + 1)) fun x => ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a x) 2
  have h2 : (‖a‖ + ‖x‖) ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖a‖ - ‖x‖)]
  have h3 := h (a + x)
  nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖x‖, mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖x‖)]

lemma integrable_quad {f : E → ℝ} (hf : Measurable f) (h : ∀ x, |f x| ≤ ‖x‖ ^ 2) :
    Integrable f (stdGaussian E) := by
  simpa using integrable_quad_shift hf h 0

/-- Integrate over the two independent parts of a Gaussian vector in turn. -/
theorem integral_split (A B : E →L[ℝ] E)
    (h : ∀ t, ‖ContinuousLinearMap.adjoint A t‖ ^ 2 + ‖ContinuousLinearMap.adjoint B t‖ ^ 2
      = ‖t‖ ^ 2) {f : E → ℝ} (hf : Measurable f) (hi : Integrable f (stdGaussian E)) :
    ∫ x, f x ∂(stdGaussian E) = ∫ x, ∫ y, f (A x + B y) ∂(stdGaussian E) ∂(stdGaussian E) ∧
      Integrable (fun x => ∫ y, f (A x + B y) ∂(stdGaussian E)) (stdGaussian E) := by
  have hm : Measurable fun q : E × E => A q.1 + B q.2 := by fun_prop
  have hs := map_split A B h
  have h1 : Integrable (fun q : E × E => f (A q.1 + B q.2))
      ((stdGaussian E).prod (stdGaussian E)) := by
    rw [← hs] at hi
    exact (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).1 hi
  refine ⟨?_, h1.integral_prod_left⟩
  rw [← integral_prod _ h1]
  conv_lhs => rw [← hs]
  exact integral_map hm.aemeasurable hf.aestronglyMeasurable

lemma integral_coord {m p : ℕ} (a : Vec m p) (q : Fin m × Fin p) :
    ∫ x, (a + x) q ^ 2 ∂(stdGaussian (Vec m p)) = a q ^ 2 + 1 := by
  have h := integral_inner_add_sq (EuclideanSpace.single q (1 : ℝ)) a
  simpa [EuclideanSpace.inner_single_left] using h

lemma coord_sq_le {m p : ℕ} (x : Vec m p) (q : Fin m × Fin p) : |x q ^ 2| ≤ ‖x‖ ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _), EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (f := fun q => x q ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ q)

lemma integrable_coord {m p : ℕ} (a : Vec m p) (q : Fin m × Fin p) :
    Integrable (fun x => (a + x) q ^ 2) (stdGaussian (Vec m p)) :=
  integrable_quad_shift (f := fun x : Vec m p => x q ^ 2) (by fun_prop)
    (fun x => coord_sq_le x q) a

lemma integral_norm_sq_shift {m p : ℕ} (a : Vec m p) :
    ∫ x, ‖a + x‖ ^ 2 ∂(stdGaussian (Vec m p)) = ‖a‖ ^ 2 + m * p := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ fun q _ => integrable_coord a q,
    Finset.sum_congr rfl fun q _ => integral_coord a q, Finset.sum_add_distrib]
  simp

end integrals

/-! ### The gain is uniform over bounded shifts of the first column -/

section smallGain

variable {a b : ℕ}

lemma split_frob {m p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : IsProj P) (t : Vec m p) :
    ‖ContinuousLinearMap.adjoint (lr (1 : Matrix (Fin m) (Fin m) ℝ) P) t‖ ^ 2
      + ‖ContinuousLinearMap.adjoint (lr (1 : Matrix (Fin m) (Fin m) ℝ) (1 - P)) t‖ ^ 2
      = ‖t‖ ^ 2 := by
  rw [adjoint_lr, adjoint_lr, hP.symm, hP.compl.symm, norm_sq_eq, norm_sq_eq, norm_sq_eq, toM_lr,
    toM_lr, Matrix.transpose_one, Matrix.one_mul, ← frobSq_split _ hP]

/-- The projection onto the first coordinate. -/
def e0 (b : ℕ) : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ :=
  Matrix.diagonal fun j => if j = 0 then 1 else 0

lemma e0_isProj : IsProj (e0 b) := by
  refine ⟨Matrix.diagonal_transpose _, ?_⟩
  rw [e0, Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  split_ifs <;> simp

lemma integral_along_succ (s : Vec (a + 1) (b + 1)) (hs : ∀ i, ∀ j : Fin b, s (i, j.succ) = 0)
    (j : Fin b) :
    ∫ x, along (s + x) j.succ ^ 2 ∂(stdGaussian (Vec (a + 1) (b + 1))) = 1 := by
  have hle : ∀ x : Vec (a + 1) (b + 1), |along x j.succ ^ 2| ≤ ‖x‖ ^ 2 := fun x => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f := fun j => along x j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ _)).trans (capt_le x)
  have hm : Measurable fun x : Vec (a + 1) (b + 1) => along x j.succ ^ 2 :=
    (measurable_along _).pow_const 2
  rw [(integral_split (lr 1 (e0 b)) (lr 1 (1 - e0 b)) (split_frob e0_isProj)
    (f := fun x => along (s + x) j.succ ^ 2) (hm.comp (by fun_prop))
    (integrable_quad_shift hm hle s)).1]
  have key : ∀ x y : Vec (a + 1) (b + 1),
      along (s + (lr 1 (e0 b) x + lr 1 (1 - e0 b) y)) j.succ
        = ⟪(ofM (Matrix.vecMulVec (dir (s + x)) (Pi.single j.succ 1)) : Vec (a + 1) (b + 1)),
            0 + y⟫ := by
    intro x y
    have hA : ∀ i k, (lr (1 : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) (e0 b) x) (i, k)
        = if k = 0 then x (i, k) else 0 := by
      intro i k
      change toM (lr 1 (e0 b) x) i k = _
      rw [toM_lr, Matrix.one_mul, e0, Matrix.mul_diagonal]
      simp
    have hB : ∀ i k, (lr (1 : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) (1 - e0 b) y) (i, k)
        = if k = 0 then 0 else y (i, k) := by
      intro i k
      change toM (lr 1 (1 - e0 b) y) i k = _
      rw [toM_lr, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, e0,
        Matrix.mul_diagonal]
      split_ifs <;> simp
    have h0 : ∀ i, (s + (lr 1 (e0 b) x + lr 1 (1 - e0 b) y) : Vec (a + 1) (b + 1)) (i, 0)
        = (s + x) (i, 0) := by
      intro i
      simp only [PiLp.add_apply, hA, hB]
      simp
    have hd : dir (s + (lr 1 (e0 b) x + lr 1 (1 - e0 b) y)) = dir (s + x) := by
      have hc : col0 (s + (lr 1 (e0 b) x + lr 1 (1 - e0 b) y)) = col0 (s + x) := funext h0
      funext i
      simp only [dir, hc, h0]
    rw [along, hd, zero_add, PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.add_apply, hA, hB, hs]
    simp [Matrix.vecMulVec_apply, Pi.single_apply, Fin.succ_ne_zero, mul_comm]
  simp only [key, integral_inner_add_sq, inner_zero_right]
  have hn : ∀ x : Vec (a + 1) (b + 1),
      ‖(ofM (Matrix.vecMulVec (dir (s + x)) (Pi.single j.succ 1)) : Vec (a + 1) (b + 1))‖ ^ 2
        = 1 := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    simp only [ofM_apply, Matrix.vecMulVec_apply, mul_pow, ← Finset.mul_sum]
    simp [Pi.single_apply, sum_dir_sq]
  simp [hn]

lemma integral_capt (s : Vec (a + 1) (b + 1)) (hs : ∀ i, ∀ j : Fin b, s (i, j.succ) = 0) :
    ∫ x, capt (s + x) ∂(stdGaussian (Vec (a + 1) (b + 1))) = ‖s‖ ^ 2 + (a + 1) + b := by
  have hle : ∀ j, ∀ x : Vec (a + 1) (b + 1), |along x j ^ 2| ≤ ‖x‖ ^ 2 := fun j x => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f := fun j => along x j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ _)).trans (capt_le x)
  simp only [capt]
  rw [integral_finsetSum _ fun j _ => integrable_quad_shift
    ((measurable_along j).pow_const 2) (hle j) s, Fin.sum_univ_succ]
  simp only [integral_along_succ s hs, along_zero_sq, nsq, col0]
  rw [integral_finsetSum _ fun i _ => integrable_coord s (i, 0),
    Finset.sum_congr rfl fun i _ => integral_coord s (i, 0), Finset.sum_add_distrib]
  have hns : ‖s‖ ^ 2 = ∑ i, s (i, 0) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ]
    simp [hs]
  simp [hns]

lemma integral_gain_pos :
    0 < ∫ x, gain x ∂(stdGaussian (Vec (a + 1 + 1) (b + 1 + 1))) := by
  have hi : Integrable (gain : Vec (a + 1 + 1) (b + 1 + 1) → ℝ) (stdGaussian _) :=
    integrable_quad measurable_gain fun x => by
      rw [abs_of_nonneg (gain_nonneg x)]; exact gain_le x
  rw [integral_pos_iff_support_of_nonneg gain_nonneg hi]
  let g : Vec (a + 1 + 1) (b + 1 + 1) → ℝ := fun x =>
    (∑ i, x (i, 0) ^ 2) * (‖x‖ ^ 2 - Metric.infDist x (lowRank 1) ^ 2)
      - ∑ j, (∑ i, x (i, 0) * x (i, j)) ^ 2
  have hg : Continuous g := by
    have := Metric.continuous_infDist_pt (lowRank 1 : Set (Vec (a + 1 + 1) (b + 1 + 1)))
    fun_prop
  have hU : IsOpen {x | 0 < g x} := isOpen_lt continuous_const hg
  have hsub : {x | 0 < g x} ⊆ Function.support (gain : Vec (a + 1 + 1) (b + 1 + 1) → ℝ) := by
    intro x hx
    have hx : 0 < g x := hx
    have hc : col0 x ≠ 0 := by
      intro h
      have h1 : ∀ i, x (i, 0) = 0 := fun i => congrFun h i
      simp [g, h1] at hx
    have hp := nsq_pos hc
    have h1 : ∀ j, along x j ^ 2 = (nsq (col0 x))⁻¹ * (∑ i, x (i, 0) * x (i, j)) ^ 2 := by
      intro j
      have : along x j = (√(nsq (col0 x)))⁻¹ * ∑ i, x (i, 0) * x (i, j) := by
        simp only [along, dir, hc, ite_false, Finset.mul_sum, mul_assoc]
      rw [this, mul_pow, inv_pow, Real.sq_sqrt hp.le]
    have h2 : g x = nsq (col0 x) * gain x := by
      simp only [g, gain, capt, h1, ← Finset.mul_sum]
      change nsq (col0 x) * _ - _ = _
      field_simp
      ring
    rw [h2] at hx
    exact ((mul_pos_iff_of_pos_left hp).1 hx).ne'
  refine lt_of_lt_of_le (hU.measure_pos _ ?_) (measure_mono hsub)
  set u : Vec (a + 1 + 1) (b + 1 + 1) := EuclideanSpace.single (0, 0) 1 with hu
  set w : Vec (a + 1 + 1) (b + 1 + 1) := EuclideanSpace.single (1, 1) 2 with hw
  refine ⟨u + w, ?_⟩
  have huw : ⟪u, w⟫ = 0 := by
    rw [hu, hw, EuclideanSpace.inner_single_left]
    simp
  have hnu : ‖u‖ = 1 := by simp [hu]
  have hnw : ‖w‖ = 2 := by simp [hw]
  have hn : ‖u + w‖ ^ 2 = 5 := by
    rw [@norm_add_sq_real, huw, hnu, hnw]; norm_num
  have hmem : w ∈ lowRank 1 := by
    have e : w = ofM (Matrix.vecMulVec (Pi.single 1 2) (Pi.single 1 1)) := by
      ext q
      obtain ⟨i, j⟩ := q
      simp only [hw, ofM_apply, Matrix.vecMulVec_apply, PiLp.single_apply,
        Prod.mk.injEq, Pi.single_apply]
      split_ifs <;> simp_all
    rw [e]
    exact ofM_mem (Matrix.rank_vecMulVec_le _ _)
  have hD : Metric.infDist (u + w) (lowRank 1) ^ 2 ≤ 1 := by
    have h1 := Metric.infDist_le_dist_of_mem (x := u + w) hmem
    rw [dist_eq_norm, add_sub_cancel_right, hnu] at h1
    calc _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ Metric.infDist_nonneg h1 2
      _ = 1 := one_pow 2
  have hc : ∀ i, (u + w) (i, 0) = if i = 0 then 1 else 0 := by
    intro i
    simp [hu, hw, PiLp.single_apply]
  have hr : ∀ j, (u + w) (0, j) = if j = 0 then 1 else 0 := by
    intro j
    simp [hu, hw, PiLp.single_apply]
  change 0 < (∑ i, (u + w) (i, 0) ^ 2) * (‖u + w‖ ^ 2 - Metric.infDist (u + w) (lowRank 1) ^ 2)
      - ∑ j, (∑ i, (u + w) (i, 0) * (u + w) (i, j)) ^ 2
  have s1 : ∑ i, (u + w) (i, 0) ^ 2 = 1 := by simp [hc]
  have s2 : ∑ j, (∑ i, (u + w) (i, 0) * (u + w) (i, j)) ^ 2 = 1 := by
    simp only [hc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hr]
    simp
  rw [s1, s2, hn]
  linarith

/-- The two-block case: for a shift of the first column by at most `L`, the discarded energy is at
most `a b - δ`. -/
theorem small_gain (ha : 1 ≤ a) (hb : 1 ≤ b) (L : ℝ) :
    ∃ δ > 0, ∀ s : Vec (a + 1) (b + 1), (∀ i, ∀ j : Fin b, s (i, j.succ) = 0) → ‖s‖ ^ 2 ≤ L ^ 2 →
      ∫ x, Metric.infDist (s + x) (lowRank 1) ^ 2 ∂(stdGaussian (Vec (a + 1) (b + 1)))
        ≤ a * b - δ := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
  refine ⟨Real.exp (-(L ^ 2 / 2)) * ∫ x, gain x ∂(stdGaussian (Vec (a + 1 + 1) (b + 1 + 1))),
    mul_pos (Real.exp_pos _) integral_gain_pos, fun s hs hL => ?_⟩
  have bg : ∀ x : Vec (a + 1 + 1) (b + 1 + 1), |gain x| ≤ ‖x‖ ^ 2 := fun x => by
    rw [abs_of_nonneg (gain_nonneg x)]; exact gain_le x
  have bc : ∀ x : Vec (a + 1 + 1) (b + 1 + 1), |capt x| ≤ ‖x‖ ^ 2 := fun x => by
    rw [abs_of_nonneg (capt_nonneg x)]; exact capt_le x
  have hn : Integrable (fun x : Vec (a + 1 + 1) (b + 1 + 1) => ‖s + x‖ ^ 2) (stdGaussian _) :=
    integrable_quad_shift (f := fun x : Vec (a + 1 + 1) (b + 1 + 1) => ‖x‖ ^ 2) (by fun_prop)
      (fun x => by rw [abs_of_nonneg (sq_nonneg _)]) s
  have hc := integrable_quad_shift measurable_capt bc s
  have hg := integrable_quad_shift measurable_gain bg s
  have h1 := integral_shift_ge s measurable_gain gain_nonneg gain_neg
    (integrable_quad measurable_gain bg) hg
  have h2 : Real.exp (-(L ^ 2 / 2)) ≤ Real.exp (-(‖s‖ ^ 2 / 2)) :=
    Real.exp_le_exp.2 (by linarith)
  have h3 := mul_le_mul_of_nonneg_right h2
    (integral_gain_pos (a := a) (b := b)).le
  have e : ∀ x : Vec (a + 1 + 1) (b + 1 + 1), Metric.infDist (s + x) (lowRank 1) ^ 2
      = ‖s + x‖ ^ 2 - capt (s + x) - gain (s + x) := fun x => by rw [gain]; ring
  simp only [e]
  have hnc : Integrable (fun x => ‖s + x‖ ^ 2 - capt (s + x)) (stdGaussian _) := hn.sub hc
  rw [integral_sub hnc hg, integral_sub hn hc, integral_norm_sq_shift, integral_capt s hs]
  push_cast
  linarith

end smallGain

end JepaIsotropy
