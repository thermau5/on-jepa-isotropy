import JepaIsotropy.Gauge

/-!
# Noise bounds and the high-probability risk guarantees

The effective-rank inequality of Koltchinskii and Lounici enters as `EffRankInequality`, which
`EffRank.lean` proves.  This file derives from it Lemma A.4, Corollaries A.5 to A.7, and the versions of
Proposition 3.12 and Theorem 3.16 that hold with probability at least `1 - δ`.
-/

namespace JepaIsotropy

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

variable {m p : ℕ}

/-! ### Matrix tools -/

lemma norm_one_le (p : ℕ) : ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ ≤ 1 :=
  IsProj.norm_le_one (P := (1 : Matrix (Fin p) (Fin p) ℝ))
    ⟨Matrix.transpose_one, Matrix.mul_one _⟩

lemma norm_one_eq (hp : 0 < p) : ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ = 1 := by
  refine le_antisymm (norm_one_le p) ?_
  have h : (1 : Matrix (Fin p) (Fin p) ℝ) ≠ 0 := by
    intro h
    have := congrFun (congrFun h ⟨0, hp⟩) ⟨0, hp⟩
    simp at this
  have h1 := Matrix.l2_opNorm_mul (1 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)
  rw [Matrix.mul_one] at h1
  have h2 := norm_pos_iff.2 h
  nlinarith

/-- The norm of a block is at most the norm of the matrix. -/
lemma norm_submatrix_le {a b c e : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) {f : Fin c → Fin a}
    {g : Fin e → Fin b} (hf : Function.Injective f) (hg : Function.Injective g) :
    ‖A.submatrix f g‖ ≤ ‖A‖ := by
  have key : ∀ {c a : ℕ} {f : Fin c → Fin a}, Function.Injective f →
      ‖(1 : Matrix (Fin a) (Fin a) ℝ).submatrix f id‖ ≤ 1 := by
    intro c a f hf
    set P := (1 : Matrix (Fin a) (Fin a) ℝ).submatrix f id with hP
    have h1 : P * Pᵀ = 1 := by
      ext i j
      simp [hP, Matrix.mul_apply, Matrix.one_apply, hf.eq_iff]
    have h2 := Matrix.l2_opNorm_conjTranspose_mul_self Pᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, h1,
      norm_transpose] at h2
    nlinarith [norm_one_le c, norm_nonneg P]
  have e1 : A.submatrix f g = (1 : Matrix (Fin a) (Fin a) ℝ).submatrix f id * A
      * ((1 : Matrix (Fin b) (Fin b) ℝ).submatrix g id)ᵀ := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [e1]
  exact norm_sandwich (key hf) (by rw [norm_transpose]; exact key hg)

/-- `λ_min(Σ_ZZ)` for `Σ_ZZ = R²`. -/
noncomputable def lamMin (R : Matrix (Fin p) (Fin p) ℝ) : ℝ := lam R (p - 1)

lemma lamMin_pos (hp : 0 < p) {R : Matrix (Fin p) (Fin p) ℝ} (hR : IsUnit R.det) :
    0 < lamMin R := by
  refine lam_pos_of_lt_rank ?_
  rw [Matrix.rank_of_isUnit R ((Matrix.isUnit_iff_isUnit_det R).2 hR), Fintype.card_fin]
  omega

lemma norm_inv_root_le (hp : 0 < p) {R : Matrix (Fin p) (Fin p) ℝ} (hR : IsUnit R.det) :
    ‖R⁻¹‖ ≤ (√(lamMin R))⁻¹ := by
  have h0 := lamMin_pos hp hR
  refine opNorm_le (inv_nonneg.2 (Real.sqrt_nonneg _)) fun x => ?_
  obtain ⟨V, hV⟩ := exists_isRightSVD R
  have hVt : (Vᵀ)ᵀ * Vᵀ = 1 := by rw [Matrix.transpose_transpose, hV.orth']
  have h1 := nsq_mul_spec hV (fun _ => 1) (R⁻¹ *ᵥ x)
  rw [spec_one hV.orth, Matrix.mul_one, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hR,
    Matrix.one_mulVec] at h1
  have h2 : lamMin R * nsq (R⁻¹ *ᵥ x) ≤ nsq x := by
    rw [h1, ← nsq_orth hVt (R⁻¹ *ᵥ x), nsq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 : lamMin R ≤ lam R i := lam_antitone R (by omega)
    simpa using mul_le_mul_of_nonneg_right h3 (sq_nonneg ((Vᵀ *ᵥ (R⁻¹ *ᵥ x)) i))
  rw [inv_pow, Real.sq_sqrt h0.le, inv_mul_eq_div, le_div_iff₀ h0]
  linarith

/-- The effective rank `Tr(M) / ‖M‖`. -/
noncomputable def effRank {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) : ℝ := M.trace / ‖M‖

lemma one_le_effRank {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosSemidef)
    (h0 : 0 < ‖M‖) : 1 ≤ effRank M := by
  obtain ⟨G, hG, -, hGG⟩ := exists_root hM
  have hg : gram G = M := by rw [gram, hG, hGG]
  have h1 : ‖M‖ = lam G 0 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self G
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hG, hGG] at h
    rw [h, ← sq, norm_eq_sing_zero, sing_sq]
  have hq : 0 < q := by
    by_contra h
    rw [h1, lam, dite_eq_right (by omega)] at h0
    exact lt_irrefl _ h0
  rw [effRank, le_div_iff₀ h0, one_mul, h1, ← hg, ← sum_lam_eq_trace]
  exact Finset.single_le_sum (fun i _ => lam_nonneg G i) (Finset.mem_range.2 hq)

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `E[(A X)(B W)ᵀ] = A E[X Wᵀ] Bᵀ`. -/
lemma moment_mulVec {a b c e : ℕ} {X : Ω → Fin b → ℝ} {W : Ω → Fin e → ℝ}
    (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ) (hW : ∀ j, MemLp (fun ω => W ω j) 2 μ)
    (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin c) (Fin e) ℝ) :
    moment μ (fun ω => A *ᵥ X ω) (fun ω => B *ᵥ W ω) = A * moment μ X W * Bᵀ := by
  have hXW : ∀ i j, Integrable (fun ω => X ω i * W ω j) μ := fun i j =>
    (hX i).integrable_mul (hW j)
  ext i j
  simp only [moment, Matrix.of_apply]
  have hpt : ∀ ω, (A *ᵥ X ω) i * (B *ᵥ W ω) j
      = ∑ l, ∑ k, A i k * B j l * (X ω k * W ω l) := by
    intro ω
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [hpt]
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ => (hXW k l).const_mul _]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun k _ => (hXW k l).const_mul _]
  exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul]; ring

lemma moment_posSemidef {q : ℕ} {X : Ω → Fin q → ℝ} (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ) :
    (moment μ X X).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, moment, Matrix.of_apply, star_trivial, mul_comm]
  · have h := moment_mulVec hX hX (Matrix.of fun (_ : Fin 1) j => x j)
      (Matrix.of fun (_ : Fin 1) j => x j)
    have h1 := congrFun (congrFun h 0) 0
    have h2 : (Matrix.of (fun (_ : Fin 1) j => x j) * moment μ X X
        * (Matrix.of fun (_ : Fin 1) j => x j)ᵀ) 0 0 = x ⬝ᵥ (moment μ X X *ᵥ x) := by
      rw [Matrix.mul_assoc]
      simp [Matrix.mul_apply, dotProduct, Matrix.mulVec]
    rw [star_trivial, ← h2, ← h1]
    simp only [moment, Matrix.of_apply]
    exact integral_nonneg fun ω => mul_self_nonneg _

end Moments

/-! ### The cited inequality -/

/-- `X` is sub-Gaussian with constant `κ`: every projection `⟨u, X⟩` has a sub-Gaussian moment
generating function with variance proxy `κ E⟨u, X⟩²`. This contains `E X = 0`. -/
def IsSubGaussian {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} (κ : NNReal) (μ : Measure Ω)
    (X : Ω → Fin q → ℝ) : Prop :=
  ∀ u : Fin q → ℝ, HasSubgaussianMGF (fun ω => u ⬝ᵥ X ω)
    (κ * Real.toNNReal (u ⬝ᵥ (moment μ X X *ᵥ u))) μ

lemma IsSubGaussian.memLp {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {κ : NNReal} {μ : Measure Ω}
    {X : Ω → Fin q → ℝ} (h : IsSubGaussian κ μ X) (j : Fin q) : MemLp (fun ω => X ω j) 2 μ := by
  have h1 := (h (Pi.single j 1)).memLp 2
  simpa using h1

/-- The right-hand side of the inequality in Lemma A.4. -/
noncomputable def etaKL {q : ℕ} (C : ℝ) (M : Matrix (Fin q) (Fin q) ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  C * ‖M‖ * (√((effRank M + Real.log (1 / δ)) / n) + (effRank M + Real.log (1 / δ)) / n)

/-- `U 1, …, U n` are i.i.d. copies of `U0`. -/
structure IsSample {Ω₀ Ω : Type} [MeasurableSpace Ω₀] [MeasurableSpace Ω] {q n : ℕ}
    (μ₀ : Measure Ω₀) (μ : Measure Ω) (U0 : Ω₀ → Fin q → ℝ) (U : Fin n → Ω → Fin q → ℝ) :
    Prop where
  indep : iIndepFun U μ
  ident : ∀ i, IdentDistrib (U i) U0 μ μ₀

/-- **The effective-rank inequality of Koltchinskii and Lounici (2017)**, with constant `C` for
sub-Gaussian constant `κ`.  `effRankInequality` in `EffRank.lean` proves it. -/
def EffRankInequality (κ : NNReal) (C : ℝ) : Prop :=
  ∀ (q n : ℕ), 0 < n → ∀ (Ω₀ Ω : Type) [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    (μ₀ : Measure Ω₀) (μ : Measure Ω) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (U0 : Ω₀ → Fin q → ℝ) (U : Fin n → Ω → Fin q → ℝ),
    IsSubGaussian κ μ₀ U0 → IsSample μ₀ μ U0 U → ∀ δ : ℝ, 0 < δ → δ < 1 →
      μ {ω | etaKL C (moment μ₀ U0 U0) n δ <
        ‖moment (empirical n) (fun i => U i ω) (fun i => U i ω) - moment μ₀ U0 U0‖}
        ≤ ENNReal.ofReal δ

/-! ### Lemma A.4 and Corollaries A.5 to A.7 -/

section Bounds

variable {Ω₀ Ω : Type} [MeasurableSpace Ω₀] [MeasurableSpace Ω] {μ₀ : Measure Ω₀}
  {μ : Measure Ω} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
  {Y0 : Ω₀ → Fin m → ℝ} {Z0 : Ω₀ → Fin p → ℝ} {n : ℕ}
  {Y : Fin n → Ω → Fin m → ℝ} {Z : Fin n → Ω → Fin p → ℝ}
  {κ : NNReal} {C : ℝ} {R : Matrix (Fin p) (Fin p) ℝ} {δ : ℝ}

/-- The joint vector `U = (Y, Z)`. -/
def joint {Ω : Type*} (Y : Ω → Fin m → ℝ) (Z : Ω → Fin p → ℝ) : Ω → Fin (m + p) → ℝ :=
  fun ω => Fin.append (Y ω) (Z ω)

lemma moment_joint_block {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → Fin m → ℝ)
    (Z : Ω → Fin p → ℝ) :
    (moment μ (joint Y Z) (joint Y Z)).submatrix (Fin.castAdd p) (Fin.natAdd m)
      = moment μ Y Z := by
  ext i j
  simp [moment, joint]

omit [IsProbabilityMeasure μ₀] in
lemma joint_memLp_right (h : IsSubGaussian κ μ₀ (joint Y0 Z0)) (j : Fin p) :
    MemLp (fun ω => Z0 ω j) 2 μ₀ := by
  simpa [joint] using h.memLp (Fin.natAdd m j)

omit [IsProbabilityMeasure μ₀] in
lemma joint_memLp_left (h : IsSubGaussian κ μ₀ (joint Y0 Z0)) (i : Fin m) :
    MemLp (fun ω => Y0 ω i) 2 μ₀ := by
  simpa [joint] using h.memLp (Fin.castAdd p i)

/-- **Lemma A.4 (joint-covariance control of cross-covariance noise).** -/
theorem cross_covariance_noise (hKL : EffRankInequality κ C) (hn : 0 < n)
    (hU : IsSubGaussian κ μ₀ (joint Y0 Z0))
    (hS : IsSample μ₀ μ (joint Y0 Z0) fun i => joint (Y i) (Z i)) (hδ : 0 < δ) (hδ1 : δ < 1) :
    μ {ω | etaKL C (moment μ₀ (joint Y0 Z0) (joint Y0 Z0)) n δ <
      ‖moment (empirical n) (fun i => Y i ω) (fun i => Z i ω) - moment μ₀ Y0 Z0‖}
      ≤ ENNReal.ofReal δ := by
  refine (measure_mono fun ω hω => ?_).trans (hKL _ n hn Ω₀ Ω μ₀ μ _ _ hU hS δ hδ hδ1)
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_lt_of_le hω ?_
  have h := norm_submatrix_le
    (moment (empirical n) (fun i => joint (Y i) (Z i) ω) (fun i => joint (Y i) (Z i) ω)
      - moment μ₀ (joint Y0 Z0) (joint Y0 Z0))
    (Fin.castAdd_injective m p) (Fin.natAdd_injective p m)
  rw [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, moment_joint_block] at h
  exact (le_of_eq (by rw [← moment_joint_block (empirical n)]; rfl)).trans h

/-- `η_n^T(δ)`. -/
noncomputable def etaT (C : ℝ) (M : Matrix (Fin (m + p)) (Fin (m + p)) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (n : ℕ) (δ : ℝ) : ℝ := etaKL C M n δ / √(lamMin R)

/-- **Corollary A.5 (whitened-operator envelope).** -/
theorem whitened_envelope (hKL : EffRankInequality κ C) (hn : 0 < n) (hp : 0 < p)
    (hU : IsSubGaussian κ μ₀ (joint Y0 Z0))
    (hS : IsSample μ₀ μ (joint Y0 Z0) fun i => joint (Y i) (Z i)) (hRs : Rᵀ = R)
    (hR : IsUnit R.det) (hδ : 0 < δ) (hδ1 : δ < 1) :
    μ {ω | etaT C (moment μ₀ (joint Y0 Z0) (joint Y0 Z0)) R n δ <
      ‖sampleT (fun i => Y i ω) (fun i => Z i ω) R - whitenedOLS μ₀ Y0 Z0 R‖}
      ≤ ENNReal.ofReal δ := by
  refine (measure_mono fun ω hω => ?_).trans (cross_covariance_noise hKL hn hU hS hδ hδ1)
  have h0 := Real.sqrt_pos.2 (lamMin_pos hp hR)
  simp only [Set.mem_ofPred_eq, etaT, div_lt_iff₀ h0] at hω ⊢
  refine lt_of_lt_of_le hω ?_
  have e : sampleT (fun i => Y i ω) (fun i => Z i ω) R - whitenedOLS μ₀ Y0 Z0 R
      = (moment (empirical n) (fun i => Y i ω) (fun i => Z i ω) - moment μ₀ Y0 Z0) * R⁻¹ := by
    rw [sampleT, whitenedOLS, hRs, Matrix.sub_mul]
  rw [e, ← le_div_iff₀ h0, div_eq_mul_inv]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_left (norm_inv_root_le hp hR) (norm_nonneg _))

/-- `η_n^Z(δ)`. -/
noncomputable def etaZ (C : ℝ) (p n : ℕ) (δ : ℝ) : ℝ :=
  C * (√((p + Real.log (1 / δ)) / n) + (p + Real.log (1 / δ)) / n)

/-- If `‖W - I‖ ≤ 1/2` then `‖W⁻¹ - I‖ ≤ 2 ‖W - I‖`. -/
lemma norm_inv_sub_one_le {W : Matrix (Fin p) (Fin p) ℝ} (h : ‖W - 1‖ ≤ 1 / 2) :
    IsUnit W.det ∧ ‖W⁻¹ - 1‖ ≤ 2 * ‖W - 1‖ := by
  have hdet : IsUnit W.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    have h1 := isUnit_one_sub_of_norm_lt_one (x := 1 - W) (by rw [norm_sub_rev]; linarith)
    rwa [sub_sub_cancel] at h1
  refine ⟨hdet, ?_⟩
  have e : W⁻¹ - 1 = -(W⁻¹ * (W - 1)) := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]; abel
  have h2 : ‖W⁻¹ - 1‖ ≤ ‖W⁻¹‖ * ‖W - 1‖ := by
    rw [e, norm_neg]; exact Matrix.l2_opNorm_mul _ _
  have h3 : ‖W⁻¹‖ ≤ 2 := by
    have h4 := norm_add_le (W⁻¹ - 1) (1 : Matrix (Fin p) (Fin p) ℝ)
    rw [sub_add_cancel] at h4
    nlinarith [norm_one_le p, norm_nonneg W⁻¹, norm_nonneg (W - 1)]
  exact h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))

/-- **Corollary A.6 (whitening-error envelope).** -/
theorem whitening_envelope (hKL : EffRankInequality κ C) (hn : 0 < n) (hp : 0 < p)
    (hZ0 : ∀ j, MemLp (fun ω => Z0 ω j) 2 μ₀)
    (hZt : IsSubGaussian κ μ₀ fun ω => R⁻¹ *ᵥ Z0 ω) (hS : IsSample μ₀ μ Z0 Z) (hRs : Rᵀ = R)
    (hR : IsUnit R.det) (hRR : R * R = moment μ₀ Z0 Z0) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hη : etaZ C p n δ ≤ 1 / 2) :
    μ {ω | 2 * etaZ C p n δ <
      ‖R * (moment (empirical n) (fun i => Z i ω) (fun i => Z i ω))⁻¹ * R - 1‖}
      ≤ ENNReal.ofReal δ := by
  have hRi : (R⁻¹)ᵀ = R⁻¹ := by rw [Matrix.transpose_nonsing_inv, hRs]
  have hI : moment μ₀ (fun ω => R⁻¹ *ᵥ Z0 ω) (fun ω => R⁻¹ *ᵥ Z0 ω) = 1 := by
    rw [moment_mulVec hZ0 hZ0, ← hRR, hRi, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR,
      Matrix.one_mul, Matrix.mul_nonsing_inv _ hR]
  have hmeas : Measurable fun z : Fin p → ℝ => R⁻¹ *ᵥ z :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hS' : IsSample μ₀ μ (fun ω => R⁻¹ *ᵥ Z0 ω) fun i ω => R⁻¹ *ᵥ Z i ω :=
    ⟨hS.indep.comp (fun _ z => R⁻¹ *ᵥ z) fun _ => hmeas, fun i => (hS.ident i).comp hmeas⟩
  have hηe : etaKL C (moment μ₀ (fun ω => R⁻¹ *ᵥ Z0 ω) (fun ω => R⁻¹ *ᵥ Z0 ω)) n δ
      = etaZ C p n δ := by
    rw [hI, etaKL, etaZ, effRank, norm_one_eq hp, Matrix.trace_one, Fintype.card_fin]
    simp
  refine (measure_mono fun ω hω => ?_).trans
    (hKL _ n hn Ω₀ Ω μ₀ μ _ _ hZt hS' δ hδ hδ1)
  rw [Set.mem_ofPred_eq, hηe, hI,
    moment_mulVec (fun _ => memLp_empirical hn _) (fun _ => memLp_empirical hn _), hRi]
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨-, h2⟩ := norm_inv_sub_one_le (hcon.trans hη)
  have e : ∀ S : Matrix (Fin p) (Fin p) ℝ, (R⁻¹ * S * R⁻¹)⁻¹ = R * S⁻¹ * R := fun S => by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hR,
      Matrix.mul_assoc]
  rw [e] at h2
  rw [Set.mem_ofPred_eq] at hω
  exact absurd hω (not_lt.2 (h2.trans (mul_le_mul_of_nonneg_left hcon zero_le_two)))

/-- `r_rel`. -/
noncomputable def relRank (M : Matrix (Fin (m + p)) (Fin (m + p)) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (T : Matrix (Fin m) (Fin p) ℝ) : ℝ :=
  p + ‖M‖ ^ 2 * effRank M / (lamMin R * ‖T‖ ^ 2)

/-- `ρ_n(δ)`. -/
noncomputable def rhoN (C : ℝ) (M : Matrix (Fin (m + p)) (Fin (m + p)) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (T : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  etaT C M R n (δ / 2) / ‖T‖

/-- `ε_n(δ)`. -/
noncomputable def epsN (C : ℝ) (p n : ℕ) (δ : ℝ) : ℝ := 2 * etaZ C p n (δ / 2)

/-- The numerical part of Corollary A.7, with `a = ‖M‖ / (√λ_min ‖T‖)`. -/
lemma noise_level_arith {C₀ a re D ℓ N : ℝ} (hC : 1 ≤ C₀) (ha : 1 ≤ a) (hre : 1 ≤ re)
    (hD : 1 ≤ D) (hℓ : 1 ≤ ℓ) (hN : 0 < N)
    (h : (18 * C₀) ^ 2 * ((D + a ^ 2 * re) * ℓ) ≤ N) :
    C₀ * a * (√((re + (ℓ - 1)) / N) + (re + (ℓ - 1)) / N)
        + 8 * (C₀ * (√((D + (ℓ - 1)) / N) + (D + (ℓ - 1)) / N))
      ≤ 18 * C₀ * √((D + a ^ 2 * re) * ℓ / N) ∧
    18 * C₀ * √((D + a ^ 2 * re) * ℓ / N) ≤ 1 := by
  set r := D + a ^ 2 * re with hr
  have ha2 : 1 ≤ a ^ 2 := one_le_pow₀ ha
  have hr1 : re ≤ r := by nlinarith
  have hr2 : D ≤ r := by nlinarith
  have hr3 : a ^ 2 * re ≤ r := by linarith
  have hrℓ : 0 ≤ r * ℓ := by positivity
  have hC2 : 1 ≤ (18 * C₀) ^ 2 := one_le_pow₀ (by linarith)
  have hle1 : r * ℓ / N ≤ 1 := by
    rw [div_le_one hN]
    nlinarith
  have key : ∀ x, 1 ≤ x → x ≤ r →
      √((x + (ℓ - 1)) / N) + (x + (ℓ - 1)) / N ≤ 2 * √(x * ℓ / N) := by
    intro x hx hxr
    have h1 : (x + (ℓ - 1)) / N ≤ x * ℓ / N :=
      div_le_div_of_nonneg_right (by nlinarith) hN.le
    have h2 : x * ℓ / N ≤ 1 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxr (by linarith)) hN.le).trans hle1
    have h3 : 0 ≤ x * ℓ / N := by positivity
    have h4 : x * ℓ / N ≤ √(x * ℓ / N) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith [Real.sqrt_le_sqrt h1]
  set s := √(r * ℓ / N) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have b1 : a * √(re * ℓ / N) ≤ s := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ a), ← Real.sqrt_mul (sq_nonneg a)]
    refine Real.sqrt_le_sqrt ?_
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr3 (by linarith)) hN.le
  have b2 : √(D * ℓ / N) ≤ s :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr2 (by linarith)) hN.le)
  constructor
  · have k1 := mul_le_mul_of_nonneg_left (key re hre hr1) (by positivity : 0 ≤ C₀ * a)
    have k2 := mul_le_mul_of_nonneg_left (key D hD hr2) (by linarith : 0 ≤ C₀)
    have k3 := mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ C₀)
    have k4 := mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ C₀)
    nlinarith
  · refine (abs_le_of_sq_le_sq' ?_ zero_le_one).2
    rw [mul_pow, hs, Real.sq_sqrt (by positivity), one_pow, ← mul_div_assoc, div_le_one hN]
    exact h

/-- **Corollary A.7 (effective noise level).**  Both events hold with probability at least
`1 - δ`, and the effective noise level is at most `18 C √(r_rel log(2e/δ) / n) ≤ 1`. -/
theorem effective_noise (hKL : EffRankInequality κ C) (hC : 1 ≤ C) (hn : 0 < n) (hp : 0 < p)
    (hU : IsSubGaussian κ μ₀ (joint Y0 Z0)) (hZt : IsSubGaussian κ μ₀ fun ω => R⁻¹ *ᵥ Z0 ω)
    (hS : IsSample μ₀ μ (joint Y0 Z0) fun i => joint (Y i) (Z i)) (hRs : Rᵀ = R)
    (hR : IsUnit R.det) (hRR : R * R = moment μ₀ Z0 Z0) (hT : whitenedOLS μ₀ Y0 Z0 R ≠ 0)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hnn : (18 * C) ^ 2 * (relRank (moment μ₀ (joint Y0 Z0) (joint Y0 Z0)) R
      (whitenedOLS μ₀ Y0 Z0 R) * Real.log (2 * Real.exp 1 / δ)) ≤ n) :
    μ {ω | ¬ (‖sampleT (fun i => Y i ω) (fun i => Z i ω) R - whitenedOLS μ₀ Y0 Z0 R‖
          ≤ rhoN C (moment μ₀ (joint Y0 Z0) (joint Y0 Z0)) R (whitenedOLS μ₀ Y0 Z0 R) n δ
            * ‖whitenedOLS μ₀ Y0 Z0 R‖ ∧
        ‖R * (moment (empirical n) (fun i => Z i ω) (fun i => Z i ω))⁻¹ * R - 1‖
          ≤ epsN C p n δ)} ≤ ENNReal.ofReal δ ∧
    rhoN C (moment μ₀ (joint Y0 Z0) (joint Y0 Z0)) R (whitenedOLS μ₀ Y0 Z0 R) n δ
        + 4 * epsN C p n δ
      ≤ 18 * C * √(relRank (moment μ₀ (joint Y0 Z0) (joint Y0 Z0)) R (whitenedOLS μ₀ Y0 Z0 R)
          * Real.log (2 * Real.exp 1 / δ) / n) ∧
    18 * C * √(relRank (moment μ₀ (joint Y0 Z0) (joint Y0 Z0)) R (whitenedOLS μ₀ Y0 Z0 R)
          * Real.log (2 * Real.exp 1 / δ) / n) ≤ 1 := by
  set M := moment μ₀ (joint Y0 Z0) (joint Y0 Z0) with hM
  set T := whitenedOLS μ₀ Y0 Z0 R with hTdef
  have hT0 : 0 < ‖T‖ := norm_pos_iff.2 hT
  have hl := lamMin_pos hp hR
  have hsl := Real.sqrt_pos.2 hl
  have hN : (0 : ℝ) < n := Nat.cast_pos.2 hn
  -- `√λ_min ‖T‖ ≤ ‖M‖`
  have hTM : √(lamMin R) * ‖T‖ ≤ ‖M‖ := by
    have h1 : moment μ₀ Y0 Z0 * R⁻¹ = T := by rw [hTdef, whitenedOLS, hRs]
    have h2 : ‖T‖ ≤ ‖moment μ₀ Y0 Z0‖ * (√(lamMin R))⁻¹ := by
      rw [← h1]
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_left (norm_inv_root_le hp hR) (norm_nonneg _))
    rw [← div_eq_mul_inv, le_div_iff₀ hsl] at h2
    have h3 := norm_submatrix_le M (Fin.castAdd_injective m p) (Fin.natAdd_injective p m)
    rw [hM, moment_joint_block, ← hM] at h3
    linarith
  have hM0 : 0 < ‖M‖ := (mul_pos hsl hT0).trans_le hTM
  have hre : 1 ≤ effRank M := one_le_effRank (moment_posSemidef hU.memLp) hM0
  have ha : 1 ≤ ‖M‖ / (√(lamMin R) * ‖T‖) := (one_le_div (mul_pos hsl hT0)).2 hTM
  have hlog : Real.log (1 / (δ / 2)) = Real.log (2 * Real.exp 1 / δ) - 1 := by
    rw [show 2 * Real.exp 1 / δ = 1 / (δ / 2) * Real.exp 1 by field_simp,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have hℓ : 1 ≤ Real.log (2 * Real.exp 1 / δ) := by
    have h1 : 0 ≤ Real.log (1 / (δ / 2)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
    linarith
  have hD : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hrel : relRank M R T
      = p + (‖M‖ / (√(lamMin R) * ‖T‖)) ^ 2 * effRank M := by
    rw [relRank, div_pow, mul_pow, Real.sq_sqrt hl.le]
    ring
  rw [hrel] at hnn ⊢
  obtain ⟨b1, b2⟩ := noise_level_arith hC ha hre hD hℓ hN hnn
  have hρ : rhoN C M R T n δ = C * (‖M‖ / (√(lamMin R) * ‖T‖))
      * (√((effRank M + (Real.log (2 * Real.exp 1 / δ) - 1)) / n)
        + (effRank M + (Real.log (2 * Real.exp 1 / δ) - 1)) / n) := by
    rw [rhoN, etaT, etaKL, hlog]
    field_simp
  have hεe : 4 * epsN C p n δ = 8 * (C * (√((p + (Real.log (2 * Real.exp 1 / δ) - 1)) / n)
        + (p + (Real.log (2 * Real.exp 1 / δ) - 1)) / n)) := by
    rw [epsN, etaZ, hlog]
    ring
  have hρ0 : 0 ≤ rhoN C M R T n δ := by
    rw [hρ]
    have : 0 ≤ Real.log (2 * Real.exp 1 / δ) - 1 := by linarith
    positivity
  rw [← hρ, ← hεe] at b1
  refine ⟨?_, b1, b2⟩
  have hη : etaZ C p n (δ / 2) ≤ 1 / 2 := by
    have : 4 * epsN C p n δ ≤ 1 := by linarith
    rw [epsN] at this
    linarith
  have hSZ : IsSample μ₀ μ Z0 Z := by
    have hmeas : Measurable fun (u : Fin (m + p) → ℝ) (j : Fin p) => u (Fin.natAdd m j) :=
      measurable_pi_iff.2 fun j => measurable_pi_apply _
    have e : ∀ {Ω : Type} (Y : Ω → Fin m → ℝ) (Z : Ω → Fin p → ℝ),
        (fun (u : Fin (m + p) → ℝ) (j : Fin p) => u (Fin.natAdd m j)) ∘ joint Y Z = Z := by
      intro Ω Y Z
      funext ω j
      simp [joint]
    constructor
    · have h1 := hS.indep.comp (fun _ u j => u (Fin.natAdd m j)) fun _ => hmeas
      simpa only [e] using h1
    · intro i
      have h1 := (hS.ident i).comp hmeas
      rwa [e, e] at h1
  have h1 := whitened_envelope hKL hn hp hU hS hRs hR (half_pos hδ) (by linarith : δ / 2 < 1)
  have h2 := whitening_envelope hKL hn hp (joint_memLp_right hU) hZt hSZ hRs hR hRR
    (half_pos hδ) (by linarith : δ / 2 < 1) hη
  have hadd : ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) = ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  rw [← hadd]
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans (add_le_add h1 h2))
  by_contra hcon
  rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_lt, not_lt] at hcon
  refine hω ⟨?_, hcon.2⟩
  rw [rhoN, div_mul_cancel₀ _ hT0.ne']
  exact hcon.1

/-! ### The guarantees with probability at least `1 - δ` -/

/-- On the event of the whitening error, the sample second moment is invertible. -/
lemma sample_det_of_event (hp : 0 < p) {S : Matrix (Fin p) (Fin p) ℝ} {ε : ℝ} (hε : ε < 1)
    (h : ‖R * S⁻¹ * R - 1‖ ≤ ε) : IsUnit S.det := by
  by_contra hcon
  rw [Matrix.nonsing_inv_apply_not_isUnit _ hcon, Matrix.mul_zero, Matrix.zero_mul, zero_sub,
    norm_neg, norm_one_eq hp] at h
  linarith

/-- **Proposition 3.12 and Theorem 3.16 with probability at least `1 - δ`.**  Outside a set of
probability at most `δ` the sample second moment is invertible, and every valid choice of the
root `G` and the singular vectors `Vh` gives both guarantees. -/
theorem risk_guarantees_whp (K d : ℕ) (hKL : EffRankInequality κ C) (hC : 1 ≤ C) (hn : 0 < n)
    (hp : 0 < p) (hU : IsSubGaussian κ μ₀ (joint Y0 Z0))
    (hZt : IsSubGaussian κ μ₀ fun ω => R⁻¹ *ᵥ Z0 ω)
    (hS : IsSample μ₀ μ (joint Y0 Z0) fun i => joint (Y i) (Z i)) (hRs : Rᵀ = R)
    (hR : IsUnit R.det) (hRR : R * R = moment μ₀ Z0 Z0) (hT : whitenedOLS μ₀ Y0 Z0 R ≠ 0)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hnn : (18 * C) ^ 2 * (relRank (moment μ₀ (joint Y0 Z0) (joint Y0 Z0)) R
      (whitenedOLS μ₀ Y0 Z0 R) * Real.log (2 * Real.exp 1 / δ)) ≤ n) :
    ∃ ρbar ≤ 18 * C * √(relRank (moment μ₀ (joint Y0 Z0) (joint Y0 Z0)) R
        (whitenedOLS μ₀ Y0 Z0 R) * Real.log (2 * Real.exp 1 / δ) / n),
      μ {ω | ¬ (IsUnit (moment (empirical n) (fun i => Z i ω) (fun i => Z i ω)).det ∧
        ∀ G Vh, Roots μ₀ Z0 (fun i => Z i ω) R G →
          ((whitenedOLS μ₀ Y0 Z0 R).rank ≤ d →
            IsRightSVD (sampleT (fun i => Y i ω) (fun i => Z i ω) R * G) Vh →
            risk K μ₀ Y0 Z0 (erm (fun i => Y i ω) (fun i => Z i ω) R G Vh d)
              ≤ oracleRisk K μ₀ Y0 Z0 R d
                + postSaturationGuarantee d K ρbar (whitenedOLS μ₀ Y0 Z0 R)) ∧
          ∀ r, 0 < r → ρbar < relGap r (whitenedOLS μ₀ Y0 Z0 R) →
            IsRightSVD (sampleT (fun i => Y i ω) (fun i => Z i ω) R * G) Vh →
            risk K μ₀ Y0 Z0 (erm (fun i => Y i ω) (fun i => Z i ω) R G Vh r)
              ≤ oracleRisk K μ₀ Y0 Z0 R r
                + oracleGuarantee r K ρbar (whitenedOLS μ₀ Y0 Z0 R))}
        ≤ ENNReal.ofReal δ := by
  obtain ⟨h1, h2, h3⟩ := effective_noise hKL hC hn hp hU hZt hS hRs hR hRR hT hδ hδ1 hnn
  refine ⟨_, h2, (measure_mono fun ω hω => ?_).trans h1⟩
  intro hev
  obtain ⟨e1, e2⟩ := hev
  refine hω ?_
  have hT0 : 0 < ‖whitenedOLS μ₀ Y0 Z0 R‖ := norm_pos_iff.2 hT
  have hρ0 : 0 ≤ rhoN C (moment μ₀ (joint Y0 Z0) (joint Y0 Z0)) R
      (whitenedOLS μ₀ Y0 Z0 R) n δ := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.1 hneg) hT0
    linarith [norm_nonneg (sampleT (fun i => Y i ω) (fun i => Z i ω) R - whitenedOLS μ₀ Y0 Z0 R)]
  have hε0 : 0 ≤ epsN C p n δ := (norm_nonneg _).trans e2
  have hYm := joint_memLp_left hU
  have hZm := joint_memLp_right hU
  refine ⟨sample_det_of_event hp (by linarith) e2, fun G Vh hG => ⟨fun hr hVh => ?_,
    fun r hr hgap hVh => ?_⟩⟩
  · exact postSaturation_risk K d hYm hZm hG hVh hr hρ0 (by linarith) e1 e2
  · exact oracle_inequality K r hr hYm hZm hG hVh hρ0 e1 e2 hgap

end Bounds

end JepaIsotropy
