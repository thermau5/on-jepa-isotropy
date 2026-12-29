import JepaIsotropy.Residual

/-!
# Proof of Lemma C.5

`discarded_energy` is Step 3, `map_refl` and `cross_nonneg` are Step 2, and `residual_bound` is
the lemma.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-! ### Step 3: the discarded energy -/

section energy

lemma rank_add_le' {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have h : LinearMap.range (A + B).mulVecLin
      ≤ LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin]
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma frobSq_mul_frame {m k n : ℕ} {W : Matrix (Fin n) (Fin k) ℝ} (hW : Wᵀ * W = 1)
    (A : Matrix (Fin m) (Fin k) ℝ) : frobSq (A * Wᵀ) = frobSq A := by
  rw [← frobSq_transpose, frobSq_eq_trace, ← frobSq_transpose A, frobSq_eq_trace]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ, hW, Matrix.one_mul]

lemma frobSq_frame_mul {m k n : ℕ} {W : Matrix (Fin n) (Fin k) ℝ} (hW : Wᵀ * W = 1)
    (A : Matrix (Fin k) (Fin m) ℝ) : frobSq (W * A) = frobSq A := by
  rw [frobSq_eq_trace, frobSq_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Wᵀ, hW, Matrix.one_mul]

lemma eq_zero_of_gram {m k : ℕ} {A : Matrix (Fin m) (Fin k) ℝ} {j : Fin k}
    (h : (Aᵀ * A) j j = 0) (i : Fin m) : A i j = 0 := by
  rw [Matrix.mul_apply] at h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_self_nonneg (A l j)).1 h i
    (Finset.mem_univ i)
  exact mul_self_eq_zero.1 h1

lemma IsProj.of_frame {k n : ℕ} {W : Matrix (Fin n) (Fin k) ℝ} (hW : Wᵀ * W = 1) :
    IsProj (W * Wᵀ) := by
  refine ⟨by rw [Matrix.transpose_mul, Matrix.transpose_transpose], ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ, hW, Matrix.one_mul]

variable {a b c : ℕ}

/-- The fit of rank at most `c + 1` built from a rank-one fit of the block `Wₗᵀ Y W`. -/
lemma infDist_block {n n' : ℕ} {A₁ : Matrix (Fin n) (Fin (c + (a + 1))) ℝ}
    {A₂ : Matrix (Fin n') (Fin (c + (b + 1))) ℝ}
    {Sl : Matrix (Fin (c + (a + 1))) (Fin c) ℝ} {Wl : Matrix (Fin (c + (a + 1))) (Fin (a + 1)) ℝ}
    {S : Matrix (Fin (c + (b + 1))) (Fin c) ℝ} {W : Matrix (Fin (c + (b + 1))) (Fin (b + 1)) ℝ}
    (hl : Frame A₁ Sl Wl) (hr : Frame A₂ S W)
    (Y : Matrix (Fin (c + (a + 1))) (Fin (c + (b + 1))) ℝ) (h0 : Wlᵀ * Y * S = 0) :
    Metric.infDist (ofM Y) (lowRank (c + 1))
      ≤ Metric.infDist (ofM (Wlᵀ * Y * W)) (lowRank 1) := by
  obtain ⟨z, hz⟩ := exists_best 1 (ofM (Wlᵀ * Y * W))
  rw [hz.infDist]
  have hmem : ofM (Sl * (Slᵀ * Y) + Wl * toM z * Wᵀ) ∈ lowRank (c + 1) := by
    refine ofM_mem ((rank_add_le' _ _).trans (add_le_add ?_ ?_))
    · refine (Matrix.rank_mul_le_left _ _).trans ?_
      simpa using Matrix.rank_le_width Sl
    · exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hz.1)
  refine (Metric.infDist_le_dist_of_mem hmem).trans (le_of_eq ?_)
  rw [dist_eq_norm]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq, norm_sq_eq, toM_sub, toM_sub, toM_ofM, toM_ofM, toM_ofM]
  have h1 : Wlᵀ * Y = Wlᵀ * Y * W * Wᵀ := by
    calc Wlᵀ * Y = Wlᵀ * Y * (S * Sᵀ + W * Wᵀ) := by rw [hr.complete, Matrix.mul_one]
      _ = Wlᵀ * Y * S * Sᵀ + Wlᵀ * Y * W * Wᵀ := by
          rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h0, Matrix.zero_mul, zero_add]
  have h2 : Y - (Sl * (Slᵀ * Y) + Wl * toM z * Wᵀ) = Wl * ((Wlᵀ * Y * W - toM z) * Wᵀ) := by
    have h3 : Y = Sl * (Slᵀ * Y) + Wl * (Wlᵀ * Y) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, hl.complete, Matrix.one_mul]
    calc Y - (Sl * (Slᵀ * Y) + Wl * toM z * Wᵀ)
        = Wl * (Wlᵀ * Y) - Wl * toM z * Wᵀ := by
          nth_rewrite 1 [h3]; abel
      _ = Wl * (Wlᵀ * Y * W * Wᵀ) - Wl * toM z * Wᵀ := by rw [← h1]
      _ = _ := by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc Wl (toM z)]
  rw [h2, frobSq_frame_mul hl.orth, frobSq_mul_frame hr.orth]

lemma frobSq_frame_le {k : ℕ} {n : ℕ} {A₁ : Matrix (Fin n) (Fin (c + (a + 1))) ℝ}
    {Sl : Matrix (Fin (c + (a + 1))) (Fin c) ℝ} {Wl : Matrix (Fin (c + (a + 1))) (Fin (a + 1)) ℝ}
    (hl : Frame A₁ Sl Wl) (N : Matrix (Fin (c + (a + 1))) (Fin k) ℝ) :
    frobSq (Wlᵀ * N) ≤ frobSq N := by
  have h : frobSq N = frobSq (Slᵀ * N) + frobSq (Wlᵀ * N) := by
    rw [frobSq_eq_trace, frobSq_eq_trace, frobSq_eq_trace, ← Matrix.trace_add]
    congr 1
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc Nᵀ * N = Nᵀ * ((Sl * Slᵀ + Wl * Wlᵀ) * N) := by rw [hl.complete, Matrix.one_mul]
      _ = _ := by rw [Matrix.add_mul, Matrix.mul_add]; simp only [Matrix.mul_assoc]
  have := frobSq_nonneg (Slᵀ * N)
  linarith

/-- **Step 3 of Lemma C.5.** `E ‖D(M + G)‖_F² ≤ a_⊥ b_⊥ - δ_L`. -/
theorem discarded_energy (ha : 1 ≤ a) (hb : 1 ≤ b) (L : ℝ) :
    ∃ δ > 0, ∀ M : Matrix (Fin (c + (a + 1))) (Fin (c + (b + 1))) ℝ, M.rank ≤ c + 1 →
      sing M c ≤ L →
      ∫ x, Metric.infDist (ofM M + x) (lowRank (c + 1)) ^ 2
        ∂(stdGaussian (Vec (c + (a + 1)) (c + (b + 1)))) ≤ a * b - δ := by
  obtain ⟨δ, hδ, hgain⟩ := small_gain ha hb L
  refine ⟨δ, hδ, fun M hM hL => ?_⟩
  obtain ⟨S, W, hr⟩ := exists_frame M
  have hWc : W * Wᵀ = 1 - S * Sᵀ := by rw [← hr.complete]; abel
  have hSW : Sᵀ * W = 0 := by
    have := congrArg Matrix.transpose hr.cross
    simpa [Matrix.transpose_mul] using this
  have hP : IsProj (S * Sᵀ) := IsProj.of_frame hr.orth_left
  have hq : ∀ x : Vec (c + (a + 1)) (c + (b + 1)),
      |Metric.infDist x (lowRank (c + 1)) ^ 2| ≤ ‖x‖ ^ 2 := by
    intro x
    obtain ⟨y, hy⟩ := exists_best (c + 1) x
    rw [abs_of_nonneg (sq_nonneg _), hy.infDist]
    have h0 : (0 : ℝ) • y ∈ lowRank (c + 1) := lowRank_smul 0 y hy.1
    have := hy.2 _ h0
    rw [zero_smul, sub_zero] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hm := measurable_infDist_sq (m := c + (a + 1)) (p := c + (b + 1)) (r := c + 1)
  obtain ⟨h1, h2⟩ := integral_split (lr 1 (S * Sᵀ)) (lr 1 (1 - S * Sᵀ)) (split_frob hP)
    (f := fun x => Metric.infDist (ofM M + x) (lowRank (c + 1)) ^ 2) (hm.comp (by fun_prop))
    (integrable_quad_shift hm hq (ofM M))
  rw [h1]
  have hconst : ∫ _x : Vec (c + (a + 1)) (c + (b + 1)), ((a : ℝ) * b - δ) ∂(stdGaussian _)
      = a * b - δ := by simp
  rw [← hconst]
  refine integral_mono h2 (integrable_const _) fun x => ?_
  -- the first `c` columns are fixed
  set X : Matrix (Fin (c + (a + 1))) (Fin (c + (b + 1))) ℝ := M + toM x * (S * Sᵀ) with hX
  obtain ⟨Sl, Wl, hl⟩ := exists_frame (X * S)ᵀ
  have hXS : Wlᵀ * (X * S) = 0 := by
    have hrk : ((X * S)ᵀ).rank ≤ c := by
      rw [Matrix.rank_transpose]
      simpa using Matrix.rank_le_width (X * S)
    have hz : (X * S)ᵀ * Wl = 0 := by
      ext i j
      refine eq_zero_of_gram ?_ i
      rw [hl.gram, Matrix.diagonal_apply_eq]
      exact lam_eq_zero_of_rank_le hrk (Nat.le_add_right _ _)
    have := congrArg Matrix.transpose hz
    simpa [Matrix.transpose_mul] using this
  -- the shift of the block
  set s : Vec (a + 1) (b + 1) := ofM (Wlᵀ * (M * W)) with hs
  have hs0 : ∀ i, ∀ j : Fin b, s (i, j.succ) = 0 := by
    intro i j
    have hMW : ∀ l, (M * W) l j.succ = 0 := by
      refine eq_zero_of_gram ?_
      rw [hr.gram, Matrix.diagonal_apply_eq]
      refine lam_eq_zero_of_rank_le hM ?_
      rw [Fin.val_succ]; omega
    rw [hs, ofM_apply, Matrix.mul_apply]
    simp [hMW]
  have hsL : ‖s‖ ^ 2 ≤ L ^ 2 := by
    rw [norm_sq_eq, hs, toM_ofM]
    refine (frobSq_frame_le hl _).trans ?_
    rw [frobSq_eq_trace, hr.gram, Matrix.trace_diagonal, Fin.sum_univ_succ]
    have h3 : ∑ j : Fin b, lam M (c + (j.succ : ℕ)) = 0 :=
      Finset.sum_eq_zero fun j _ => lam_eq_zero_of_rank_le hM (by rw [Fin.val_succ]; omega)
    rw [h3, add_zero, Fin.val_zero, add_zero, ← sing_sq]
    exact pow_le_pow_left₀ (sing_nonneg _ _) hL 2
  have hco : ∀ t, ‖ContinuousLinearMap.adjoint (lr Wlᵀ W) t‖ = ‖t‖ := by
    intro t
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [adjoint_lr, norm_sq_eq, norm_sq_eq, toM_lr, Matrix.transpose_transpose,
      frobSq_mul_frame hr.orth, frobSq_frame_mul hl.orth]
  have hblock : ∀ y : Vec (c + (a + 1)) (c + (b + 1)),
      Metric.infDist (ofM M + (lr 1 (S * Sᵀ) x + lr 1 (1 - S * Sᵀ) y)) (lowRank (c + 1)) ^ 2
        ≤ Metric.infDist (s + lr Wlᵀ W y) (lowRank 1) ^ 2 := by
    intro y
    have e1 : ofM M + (lr 1 (S * Sᵀ) x + lr 1 (1 - S * Sᵀ) y)
        = ofM (X + toM y * (W * Wᵀ)) := by
      have : toM (ofM M + (lr 1 (S * Sᵀ) x + lr 1 (1 - S * Sᵀ) y))
          = X + toM y * (W * Wᵀ) := by
        rw [toM_add, toM_add, toM_lr, toM_lr, toM_ofM, Matrix.one_mul, Matrix.one_mul, hX, hWc,
          add_assoc]
      rw [← this, ofM_toM]
    have e2 : s + lr Wlᵀ W y = ofM (Wlᵀ * (X + toM y * (W * Wᵀ)) * W) := by
      have : toM (s + lr Wlᵀ W y) = Wlᵀ * (X + toM y * (W * Wᵀ)) * W := by
        rw [toM_add, hs, toM_ofM, toM_lr, hX]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hSW, hr.orth,
          Matrix.mul_zero, add_zero, Matrix.mul_one]
      rw [← this, ofM_toM]
    rw [e1, e2]
    refine pow_le_pow_left₀ Metric.infDist_nonneg (infDist_block hl hr _ ?_) 2
    rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add, hXS]
    simp only [Matrix.mul_assoc, hr.cross, Matrix.mul_zero, add_zero]
  have hq1 : ∀ x : Vec (a + 1) (b + 1), |Metric.infDist x (lowRank 1) ^ 2| ≤ ‖x‖ ^ 2 := by
    intro x
    rw [abs_of_nonneg (sq_nonneg _)]
    have := infDist_sq_le x
    have := capt_nonneg x
    linarith
  have hm1 := measurable_infDist_sq (m := a + 1) (p := b + 1) (r := 1)
  have hm1' : Measurable fun z : Vec (a + 1) (b + 1) =>
      Metric.infDist (s + z) (lowRank 1) ^ 2 := hm1.comp (by fun_prop)
  have hi1 := integrable_quad_shift hm1 hq1 s
  have hmap := map_coisometry (lr Wlᵀ W : Vec (c + (a + 1)) (c + (b + 1)) →L[ℝ] _) hco
  have hLm : AEMeasurable (lr Wlᵀ W : Vec (c + (a + 1)) (c + (b + 1)) →L[ℝ] Vec (a + 1) (b + 1))
      (stdGaussian _) := (ContinuousLinearMap.continuous _).measurable.aemeasurable
  have h4 : ∫ y, Metric.infDist (s + lr Wlᵀ W y) (lowRank 1) ^ 2
      ∂(stdGaussian (Vec (c + (a + 1)) (c + (b + 1)))) ≤ a * b - δ := by
    rw [← integral_map hLm (f := fun z => Metric.infDist (s + z) (lowRank 1) ^ 2)
      hm1'.aestronglyMeasurable, hmap]
    exact hgain s hs0 hsL
  have hi2 : Integrable (fun y => Metric.infDist (s + lr Wlᵀ W y) (lowRank 1) ^ 2)
      (stdGaussian (Vec (c + (a + 1)) (c + (b + 1)))) := by
    rw [← hmap] at hi1
    exact (integrable_map_measure hm1'.aestronglyMeasurable hLm).1 hi1
  refine le_trans (integral_mono_of_nonneg ?_ hi2 ?_) h4
  · exact Filter.Eventually.of_forall fun _ => sq_nonneg _
  · exact Filter.Eventually.of_forall hblock

end energy

/-! ### Step 2: flip the sign of the discarded part -/

section flip

variable {m p r : ℕ}

/-- `X = [X]_r + D(X) ↦ [X]_r - D(X)`. -/
noncomputable def flip (r : ℕ) (x : Vec m p) : Vec m p := (2 : ℝ) • grad (lowRank r) x - x

lemma measurable_flip : Measurable (flip r : Vec m p → Vec m p) :=
  ((measurable_grad _).const_smul (2 : ℝ)).sub measurable_id

/-- Where the best approximation is unique, the flip is an orthogonal matrix on the left. -/
lemma flip_eq {x y : Vec m p} (h : IsBest (lowRank r) x y)
    (hd : DifferentiableAt ℝ (pot (lowRank r)) x) :
    ∃ O : Matrix (Fin m) (Fin m) ℝ, Oᵀ * O = 1 ∧ flip r x = lmul O x ∧ lmul O y = y := by
  obtain ⟨P, hP, hy⟩ := h.exists_proj
  have hy' : toM y = P * toM x := by rw [hy, toM_lmul]
  refine ⟨(2 : ℝ) • P - 1, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_smul, hP.symm, Matrix.transpose_one]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hP.idem,
      Matrix.one_mul, Matrix.mul_one]
    module
  · have : toM (flip r x) = toM (lmul ((2 : ℝ) • P - 1) x) := by
      rw [flip, h.grad_eq hd, toM_sub, toM_smul, hy', toM_lmul, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.one_mul]
    simpa using congrArg ofM this
  · have : toM (lmul ((2 : ℝ) • P - 1) y) = toM y := by
      rw [toM_lmul, hy', Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_assoc,
        hP.idem]
      module
    simpa using congrArg ofM this

lemma map_lmul_orth {O : Matrix (Fin m) (Fin m) ℝ} (hO : Oᵀ * O = 1) :
    (stdGaussian (Vec m p)).map (lmul O) = stdGaussian (Vec m p) := by
  refine map_coisometry _ fun t => ?_
  rw [adjoint_lmul]
  refine norm_lmul_orth ?_ t
  rw [Matrix.transpose_transpose]
  exact mul_eq_one_comm.1 hO

/-- The flip commutes with every fixed orthogonal matrix. -/
lemma flip_lmul {O : Matrix (Fin m) (Fin m) ℝ} (hO : Oᵀ * O = 1) :
    ∀ᵐ x ∂(stdGaussian (Vec m p)), flip r (lmul O x) = lmul O (flip r x) := by
  have h1 := ae_differentiable_pot (lowRank r : Set (Vec m p))
  have h2 : ∀ᵐ x ∂(stdGaussian (Vec m p)),
      DifferentiableAt ℝ (pot (lowRank r)) (lmul O x : Vec m p) := by
    have h3 := h1
    rw [← map_lmul_orth (p := p) hO] at h3
    exact ae_of_ae_map (ContinuousLinearMap.continuous _).measurable.aemeasurable h3
  filter_upwards [h1, h2] with x hx1 hx2
  obtain ⟨y, hy⟩ := exists_best r x
  rw [flip, flip, hy.grad_eq hx1, (hy.orthogonal hO).grad_eq hx2, map_sub, map_smul]

/-- The orthogonal group. -/
abbrev Orth (m : ℕ) := unitary (Matrix (Fin m) (Fin m) ℝ)

instance : MeasurableSpace (Orth m) := borel _
instance : BorelSpace (Orth m) := ⟨rfl⟩

/-- The matrix `Oᵀ`. -/
def orthT (O : Orth m) : Matrix (Fin m) (Fin m) ℝ := (O : Matrix (Fin m) (Fin m) ℝ)ᵀ

lemma orthT_orth (O : Orth m) : (orthT O)ᵀ * (orthT O) = 1 := by
  rw [orthT, Matrix.transpose_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Unitary.mul_star_self_of_mem O.2

/-- The transpose of an orthogonal matrix as an element of the group. -/
def orthOf (F : Matrix (Fin m) (Fin m) ℝ) (hF : Fᵀ * F = 1) : Orth m :=
  ⟨Fᵀ, Unitary.mem_iff.2 (by
    have h : star Fᵀ = F := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose]
    rw [h]
    exact ⟨mul_eq_one_comm.1 hF, hF⟩)⟩

lemma orthT_mul (F : Matrix (Fin m) (Fin m) ℝ) (hF : Fᵀ * F = 1) (O : Orth m) :
    orthT (orthOf F hF * O) = (orthT O) * F := by
  rw [orthT, orthT, Submonoid.coe_mul, Matrix.transpose_mul]
  exact congrArg _ (Matrix.transpose_transpose F)

/-- The rotation `(O, X) ↦ Oᵀ X`. -/
noncomputable def rot (q : Orth m × Vec m p) : Vec m p := lmul (orthT q.1) q.2

lemma continuous_rot : Continuous (rot : Orth m × Vec m p → Vec m p) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have e : ∀ q : Orth m × Vec m p, ((orthT q.1) * toM q.2 * (1 : Matrix (Fin p) (Fin p) ℝ)) i.1 i.2
      = ∑ l, (q.1 : Matrix (Fin m) (Fin m) ℝ) l i.1 * q.2 (l, i.2) := by
    intro q; rw [Matrix.mul_one, Matrix.mul_apply]; rfl
  refine Continuous.congr ?_ fun q => (e q).symm
  refine continuous_finsetSum _ fun l _ => ?_
  have h1 : Continuous fun q : Orth m × Vec m p => (q.1 : Matrix (Fin m) (Fin m) ℝ) l i.1 :=
    (continuous_subtypeVal.comp continuous_fst).matrix_elem l i.1
  have h2 : Continuous fun q : Orth m × Vec m p => q.2 (l, i.2) := by fun_prop
  exact h1.mul h2

lemma measurable_rot : Measurable (rot : Orth m × Vec m p → Vec m p) := continuous_rot.measurable

lemma measurable_pair_flip : Measurable fun q : Orth m × Vec m p => (q.1, flip r q.2) :=
  Measurable.prodMk measurable_fst (measurable_flip.comp measurable_snd)

/-- The Haar probability measure on the orthogonal group. -/
noncomputable def orthHaar (m : ℕ) : Measure (Orth m) := Measure.haarMeasure ⊤

instance : IsProbabilityMeasure (orthHaar m) := ⟨Measure.haarMeasure_self⟩

instance : (orthHaar m).IsMulLeftInvariant := by unfold orthHaar; infer_instance

/-- Averaging over the orthogonal group does not see a fixed orthogonal factor. -/
lemma lintegral_rot (F : Matrix (Fin m) (Fin m) ℝ) (hF : Fᵀ * F = 1) (f : Vec m p → ENNReal)
    (x : Vec m p) :
    ∫⁻ O, f (lmul (orthT O) (lmul F x : Vec m p)) ∂(orthHaar m)
      = ∫⁻ O, f (lmul (orthT O) x) ∂(orthHaar m) := by
  rw [← lintegral_mul_left_eq_self (fun O : Orth m => f (lmul (orthT O) x)) (orthOf F hF)]
  refine lintegral_congr fun O => ?_
  have : toM (lmul (orthT O) (lmul F x : Vec m p) : Vec m p)
      = toM (lmul (orthT (orthOf F hF * O)) x : Vec m p) := by
    rw [toM_lmul, toM_lmul, toM_lmul, orthT_mul, Matrix.mul_assoc]
  exact congrArg f (by simpa using congrArg ofM this)

/-- **Step 2 of Lemma C.5.** `([X]_d, D(X))` and `([X]_d, -D(X))` have the same distribution. -/
theorem map_flip : (stdGaussian (Vec m p)).map (flip r) = stdGaussian (Vec m p) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf measurable_flip]
  have hfl : Measurable fun q : Orth m × Vec m p => f (rot q) := hf.comp measurable_rot
  have hfr : Measurable fun q : Orth m × Vec m p => f (rot (q.1, flip r q.2)) :=
    hfl.comp measurable_pair_flip
  have step1 : ∀ O : Orth m, ∫⁻ x, f (rot (O, flip r x)) ∂(stdGaussian (Vec m p))
      = ∫⁻ x, f (flip r x) ∂(stdGaussian (Vec m p)) := by
    intro O
    have h : Measurable fun x : Vec m p => f (flip r x) := hf.comp measurable_flip
    conv_rhs => rw [← map_lmul_orth (p := p) (orthT_orth O)]
    rw [lintegral_map h (ContinuousLinearMap.continuous _).measurable]
    refine lintegral_congr_ae ?_
    filter_upwards [flip_lmul (p := p) (r := r) (orthT_orth O)] with x hx
    rw [hx, rot]
  have step2 : ∀ O : Orth m, ∫⁻ x, f (rot (O, x)) ∂(stdGaussian (Vec m p))
      = ∫⁻ x, f x ∂(stdGaussian (Vec m p)) := by
    intro O
    conv_rhs => rw [← map_lmul_orth (p := p) (orthT_orth O)]
    rw [lintegral_map hf (ContinuousLinearMap.continuous _).measurable]
    rfl
  have c1 : ∫⁻ x, ∫⁻ O, f (rot (O, flip r x)) ∂(orthHaar m) ∂(stdGaussian (Vec m p))
      = ∫⁻ x, f (flip r x) ∂(stdGaussian (Vec m p)) := by
    rw [← lintegral_lintegral_swap hfr.aemeasurable, lintegral_congr step1, lintegral_const,
      measure_univ, mul_one]
  have c2 : ∫⁻ x, ∫⁻ O, f (rot (O, x)) ∂(orthHaar m) ∂(stdGaussian (Vec m p))
      = ∫⁻ x, f x ∂(stdGaussian (Vec m p)) := by
    rw [← lintegral_lintegral_swap hfl.aemeasurable, lintegral_congr step2, lintegral_const,
      measure_univ, mul_one]
  rw [← c1, ← c2]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_differentiable_pot (lowRank r : Set (Vec m p))] with x hx
  obtain ⟨y, hy⟩ := exists_best r x
  obtain ⟨F, hF, hFx, -⟩ := flip_eq hy hx
  rw [hFx]
  exact lintegral_rot F hF f x

/-- The discarded part, for the measurable choice of the truncation. -/
noncomputable def disc (r : ℕ) (x : Vec m p) : Vec m p := x - grad (lowRank r) x

lemma measurable_disc : Measurable (disc r : Vec m p → Vec m p) :=
  measurable_id.sub (measurable_grad _)

lemma norm_disc_le (x : Vec m p) : ‖disc r x‖ ≤ ‖x‖ := by
  by_cases hd : DifferentiableAt ℝ (pot (lowRank r)) x
  · obtain ⟨y, hy⟩ := exists_best r x
    rw [disc, hy.grad_eq hd]
    have h0 : (0 : ℝ) • y ∈ lowRank r := lowRank_smul 0 y hy.1
    simpa using hy.2 _ h0
  · have : grad (lowRank r) x = 0 := by rw [grad, fderiv_zero_of_not_differentiableAt hd, map_zero]
    rw [disc, this, sub_zero]

lemma integrable_inner_disc (M : Vec m p) :
    Integrable (fun x => ⟪M, disc r (M + x)⟫) (stdGaussian (Vec m p)) := by
  refine integrable_of_quadratic
    ((measurable_const.inner measurable_disc).comp (by fun_prop : Measurable fun x => M + x))
    (‖M‖ ^ 2 + ‖M‖) fun x => ?_
  have h1 := abs_real_inner_le_norm M (disc r (M + x))
  have h2 := (norm_disc_le (r := r) (M + x)).trans (norm_add_le M x)
  have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg M)
  have h4 : ‖x‖ ≤ ‖x‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
  have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg M)
  have h6 : 0 ≤ ‖M‖ ^ 2 * ‖x‖ ^ 2 := by positivity
  nlinarith

/-- `E ⟨M, D(M + G)⟩ ≥ 0`. -/
theorem cross_nonneg (M : Vec m p) :
    0 ≤ ∫ x, ⟪M, disc r (M + x)⟫ ∂(stdGaussian (Vec m p)) := by
  have hm : Measurable fun x : Vec m p => ⟪M, disc r x⟫ := measurable_const.inner measurable_disc
  rw [integral_shift M hm]
  have hi := integrable_shift M hm (integrable_inner_disc M)
  have hh : Measurable fun x => tilt M x * ⟪M, disc r x⟫ := (measurable_tilt M).mul hm
  have e1 : ∫ x, tilt M (flip r x) * ⟪M, disc r (flip r x)⟫ ∂(stdGaussian (Vec m p))
      = ∫ x, tilt M x * ⟪M, disc r x⟫ ∂(stdGaussian (Vec m p)) := by
    have h := integral_map (μ := stdGaussian (Vec m p)) (φ := flip r) measurable_flip.aemeasurable
      (f := fun x => tilt M x * ⟪M, disc r x⟫) hh.aestronglyMeasurable
    rw [map_flip] at h
    exact h.symm
  have hi2 : Integrable (fun x => tilt M (flip r x) * ⟪M, disc r (flip r x)⟫)
      (stdGaussian (Vec m p)) := by
    have h : Integrable (fun x => tilt M x * ⟪M, disc r x⟫)
        ((stdGaussian (Vec m p)).map (flip r)) := by rwa [map_flip]
    exact (integrable_map_measure hh.aestronglyMeasurable measurable_flip.aemeasurable).1 h
  have h1 := ae_differentiable_pot (lowRank r : Set (Vec m p))
  have h2 : ∀ᵐ x ∂(stdGaussian (Vec m p)),
      DifferentiableAt ℝ (pot (lowRank r)) (flip r x : Vec m p) := by
    have h3 := h1
    rw [← map_flip (m := m) (p := p) (r := r)] at h3
    exact ae_of_ae_map measurable_flip.aemeasurable h3
  have key : 0 ≤ ∫ x, (tilt M x * ⟪M, disc r x⟫ + tilt M (flip r x) * ⟪M, disc r (flip r x)⟫)
      ∂(stdGaussian (Vec m p)) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [h1, h2] with x hx1 hx2
    obtain ⟨y, hy⟩ := exists_best r x
    obtain ⟨F, hF, hFx, hFy⟩ := flip_eq hy hx1
    have hy2 : IsBest (lowRank r) (flip r x) y := by
      have := hy.orthogonal hF
      rwa [← hFx, hFy] at this
    have d1 : disc r x = x - y := by rw [disc, hy.grad_eq hx1]
    have f1 : flip r x = (2 : ℝ) • y - x := by rw [flip, hy.grad_eq hx1]
    have d2 : disc r (flip r x) = -(x - y) := by
      rw [disc, hy2.grad_eq hx2, f1]; module
    have t1 : tilt M x = Real.exp (⟪M, y⟫ - ‖M‖ ^ 2 / 2) * Real.exp ⟪M, x - y⟫ := by
      rw [tilt, ← Real.exp_add, inner_sub_right]; congr 1; ring
    have t2 : tilt M (flip r x)
        = Real.exp (⟪M, y⟫ - ‖M‖ ^ 2 / 2) * Real.exp (-⟪M, x - y⟫) := by
      rw [tilt, ← Real.exp_add, f1, inner_sub_right, inner_sub_right, inner_smul_right]
      congr 1; ring
    rw [d1, d2, t1, t2, inner_neg_right]
    set η := ⟪M, x - y⟫
    have h5 : 0 ≤ η * (Real.exp η - Real.exp (-η)) := by
      rcases le_total 0 η with h | h
      · exact mul_nonneg h (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))
      · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 (Real.exp_le_exp.2 (by linarith)))
    have h6 := mul_nonneg (Real.exp_pos (⟪M, y⟫ - ‖M‖ ^ 2 / 2)).le h5
    change (0 : ℝ) ≤ _
    linarith
  rw [integral_add hi hi2, e1] at key
  linarith

end flip

/-! ### The lemma -/

/-- **Lemma C.5.** `t` is any choice of the truncation `[·]_d`, and singular values are indexed
from `0`, so `sing M (d - 1)` is `σ_d(M)`. -/
theorem residual_bound {m p d : ℕ} (hd : 1 ≤ d) (hdm : d < m) (hdp : d < p) (L : ℝ) :
    ∃ δ > 0, ∀ M : Matrix (Fin m) (Fin p) ℝ, M.rank ≤ d → sing M (d - 1) ≤ L →
      ∀ t : Vec m p → Vec m p, (∀ x, IsBest (lowRank d) x (t x)) →
        d * (m + p - d) + δ ≤ ∫ x, ‖t (ofM M + x) - ofM M‖ ^ 2 ∂(stdGaussian (Vec m p)) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨a, rfl⟩ : ∃ a, m = c + (a + 1) := ⟨m - c - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, p = c + (b + 1) := ⟨p - c - 1, by omega⟩
  obtain ⟨δ, hδ, hE⟩ := discarded_energy (c := c) (a := a) (b := b) (by omega) (by omega) L
  refine ⟨δ, hδ, fun M hM hL t ht => ?_⟩
  have h1 := hE M hM (by simpa using hL)
  have h2 := cross_nonneg (r := c + 1) (ofM M)
  -- the shifted truncation is differentiable almost surely
  have hae : ∀ᵐ x ∂(stdGaussian (Vec (c + (a + 1)) (c + (b + 1)))),
      DifferentiableAt ℝ (pot (lowRank (c + 1))) (ofM M + x) := by
    have h3 : ∀ᵐ x ∂((stdGaussian (Vec (c + (a + 1)) (c + (b + 1)))).map fun x => ofM M + x),
        DifferentiableAt ℝ (pot (lowRank (c + 1))) x := by
      rw [map_shift]
      exact (withDensity_absolutelyContinuous _ _).ae_le (ae_differentiable_pot _)
    exact ae_of_ae_map (by fun_prop) h3
  -- Step 1
  have e : (fun x => ‖t (ofM M + x) - ofM M‖ ^ 2)
      =ᵐ[stdGaussian (Vec (c + (a + 1)) (c + (b + 1)))]
      fun x => ‖(0 : Vec (c + (a + 1)) (c + (b + 1))) + x‖ ^ 2
        - Metric.infDist (ofM M + x) (lowRank (c + 1)) ^ 2
        + 2 * ⟪ofM M, disc (c + 1) (ofM M + x)⟫ := by
    filter_upwards [hae] with x hx
    have hb := ht (ofM M + x)
    have ho := hb.orth lowRank_smul
    rw [hb.infDist, disc, hb.grad_eq hx, zero_add]
    set y := t (ofM M + x)
    set D := ofM M + x - y with hD
    have ey : y - ofM M = x - D := by rw [hD]; abel
    have ex : ⟪x, D⟫ = ‖D‖ ^ 2 - ⟪ofM M, D⟫ := by
      have : x = y + D - ofM M := by rw [hD]; abel
      nth_rewrite 1 [this]
      rw [inner_sub_left, inner_add_left, ho, real_inner_self_eq_norm_sq]
      ring
    rw [ey, @norm_sub_sq_real, ex]
    ring
  rw [integral_congr_ae e]
  have i1 : Integrable (fun x : Vec (c + (a + 1)) (c + (b + 1)) =>
      ‖(0 : Vec (c + (a + 1)) (c + (b + 1))) + x‖ ^ 2) (stdGaussian _) :=
    integrable_quad_shift (f := fun x : Vec (c + (a + 1)) (c + (b + 1)) => ‖x‖ ^ 2)
      (by fun_prop) (fun x => by rw [abs_of_nonneg (sq_nonneg _)]) 0
  have i2 : Integrable (fun x : Vec (c + (a + 1)) (c + (b + 1)) =>
      Metric.infDist (ofM M + x) (lowRank (c + 1)) ^ 2) (stdGaussian _) := by
    refine integrable_quad_shift measurable_infDist_sq (fun x => ?_) _
    rw [abs_of_nonneg (sq_nonneg _), (ht x).infDist]
    have h0 : (0 : ℝ) • t x ∈ lowRank (c + 1) := lowRank_smul 0 _ (ht x).1
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using (ht x).2 _ h0) 2
  have i3 := (integrable_inner_disc (r := c + 1) (ofM M : Vec (c + (a + 1)) (c + (b + 1)))).const_mul 2
  have i12 : Integrable (fun x : Vec (c + (a + 1)) (c + (b + 1)) =>
      ‖(0 : Vec (c + (a + 1)) (c + (b + 1))) + x‖ ^ 2
        - Metric.infDist (ofM M + x) (lowRank (c + 1)) ^ 2) (stdGaussian _) := i1.sub i2
  rw [integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_norm_sq_shift]
  simp only [norm_zero]
  push_cast
  nlinarith

end JepaIsotropy
