import JepaIsotropy.Noise
import JepaIsotropy.NoiseScale

/-!
# The expected risk `r_n(T)` and Regime 3 of the proof of Proposition 4.3

`expRisk` is `r_n(T)` in the form (C.10.1), an average over the noise `G` and the sample Gram
matrix `Q_n`.  `noise_scale_bound` is Regime 3: Lemma C.5 bounds `r_n(T) / v` below when
`λ_d(T) < L v`.

Regime 3 uses the event `‖Q_n - I‖ ≤ 1/2` in place of `1/2 ≤ ‖Q_n‖ ≤ 2`, because `Q_n` is
invertible on it for every sample.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder

variable {m p n : ℕ}

/-! ### Definitions -/

/-- The data matrix with rows `z k`. -/
def dataM (z : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun k i => z k i

/-- The sample Gram matrix `Q_n = Zᵀ Z / n`. -/
noncomputable def gramOf (z : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • gram (dataM z)

/-- The law of `n` independent `N(0, I_p)` rows. -/
noncomputable def rows (n p : ℕ) : Measure (Fin n → EuclideanSpace ℝ (Fin p)) :=
  Measure.pi fun _ => stdGaussian (EuclideanSpace ℝ (Fin p))

instance : IsProbabilityMeasure (rows n p) := by unfold rows; infer_instance

/-- The risk given the Gram matrix `Q`, for a choice `t` of the truncation. -/
noncomputable def condRisk (t : Vec m p → Vec m p) (T : Matrix (Fin m) (Fin p) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (v : ℝ) : ENNReal :=
  ∫⁻ g, ENNReal.ofReal (‖lr (1 : Matrix (Fin m) (Fin m) ℝ) (CFC.sqrt Q)⁻¹
    (t (ofM (T * CFC.sqrt Q) + √v • g) - ofM (T * CFC.sqrt Q))‖ ^ 2) ∂(stdGaussian (Vec m p))

/-- The expected risk `r_n(T)`. -/
noncomputable def expRisk (t : Vec m p → Vec m p) (T : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) (v : ℝ) :
    ENNReal :=
  ∫⁻ z, condRisk t T (gramOf z) v ∂(rows n p)

/-! ### Matrix facts -/

lemma frobSq_mul_le (A : Matrix (Fin m) (Fin p) ℝ) (B : Matrix (Fin p) (Fin n) ℝ) :
    frobSq (A * B) ≤ frobSq A * ‖B‖ ^ 2 := by
  have h : ∀ i, ∑ j, (A * B) i j ^ 2 ≤ ‖B‖ ^ 2 * ∑ j, A i j ^ 2 := by
    intro i
    have h1 := nsq_mulVec_le Bᵀ (A i)
    rw [norm_transpose] at h1
    have h2 : Bᵀ *ᵥ (A i) = (A * B) i := by
      funext j
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
    rwa [h2] at h1
  unfold frobSq
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (h i).trans (le_of_eq (mul_comm _ _))

lemma opNorm_sq_le_frobSq (A : Matrix (Fin m) (Fin p) ℝ) : ‖A‖ ^ 2 ≤ frobSq A := by
  have h : ‖A‖ ≤ √(frobSq A) := by
    refine opNorm_le (Real.sqrt_nonneg _) fun x => ?_
    rw [Real.sq_sqrt (frobSq_nonneg A), nsq, frobSq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x
    exact h
  calc ‖A‖ ^ 2 ≤ √(frobSq A) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = frobSq A := Real.sq_sqrt (frobSq_nonneg A)

/-- `σ_{r+1}(T B) ≤ σ_{r+1}(T) ‖B‖`. -/
lemma sing_mul_le (T : Matrix (Fin m) (Fin p) ℝ) (B : Matrix (Fin p) (Fin p) ℝ) (r : ℕ) :
    sing (T * B) r ≤ sing T r * ‖B‖ := by
  obtain ⟨V, hV⟩ := exists_isRightSVD T
  have hr : (trunc T V r * B).rank ≤ r := (Matrix.rank_mul_le_left _ _).trans (rank_trunc_le _ _ _)
  refine (sing_le_norm_sub hr).trans ?_
  have e : T * B - trunc T V r * B = T * (1 - topProj V r) * B := by
    rw [trunc, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [e]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mul_compl_le hV r) (norm_nonneg _))

lemma gramOf_nonneg (z : Fin n → EuclideanSpace ℝ (Fin p)) : 0 ≤ gramOf z :=
  ((gram_posSemidef _).smul (by positivity)).nonneg

section root

variable {Q : Matrix (Fin p) (Fin p) ℝ}

lemma root_mul (hQ : 0 ≤ Q) : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ

lemma root_symm (Q : Matrix (Fin p) (Fin p) ℝ) : (CFC.sqrt Q)ᵀ = CFC.sqrt Q := by
  have h := (CFC.sqrt_nonneg Q).posSemidef.1
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

lemma norm_root_sq (hQ : 0 ≤ Q) : ‖CFC.sqrt Q‖ ^ 2 = ‖Q‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (CFC.sqrt Q)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, root_symm, root_mul hQ] at h
  rw [h, sq]

lemma root_det (hQ : 0 ≤ Q) (h : IsUnit Q.det) : IsUnit (CFC.sqrt Q).det := by
  rw [← root_mul hQ, Matrix.det_mul] at h
  exact isUnit_of_mul_isUnit_left h

lemma isUnit_det_of_near (h : ‖Q - 1‖ ≤ 1 / 2) : IsUnit Q.det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  have h1 : ‖1 - Q‖ < 1 := by rw [norm_sub_rev]; linarith
  have := (Units.oneSub (1 - Q) h1).isUnit
  rwa [Units.val_oneSub, sub_sub_cancel] at this

end root

/-! ### Regime 3 for a fixed Gram matrix -/

lemma IsBest.smul {r : ℕ} {x y : Vec m p} (h : IsBest (lowRank r) x y) {c : ℝ} (hc : 0 < c) :
    IsBest (lowRank r) (c • x) (c • y) := by
  refine ⟨lowRank_smul c y h.1, fun z hz => ?_⟩
  have e : z = c • (c⁻¹ • z) := by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  rw [e, ← smul_sub, ← smul_sub, norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (h.2 _ (lowRank_smul _ z hz)) (norm_nonneg _)

/-- The weight `1 / ‖Q‖` on the event `‖Q - I‖ ≤ 1/2`. -/
noncomputable def wt (Q : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  if ‖Q - 1‖ ≤ 1 / 2 then ‖Q‖⁻¹ else 0

lemma norm_near (hp : 0 < p) {Q : Matrix (Fin p) (Fin p) ℝ} (h : ‖Q - 1‖ ≤ 1 / 2) :
    1 / 2 ≤ ‖Q‖ ∧ ‖Q‖ ≤ 2 := by
  have h1 := norm_one_eq hp
  have h2 := norm_sub_norm_le (1 : Matrix (Fin p) (Fin p) ℝ) Q
  have h3 := norm_sub_norm_le Q (1 : Matrix (Fin p) (Fin p) ℝ)
  rw [norm_sub_rev] at h2
  constructor <;> linarith

/-- **Regime 3, given `Q_n`.** -/
theorem condRisk_ge {d : ℕ} (hd : 1 ≤ d) (hdm : d < m) (hdp : d < p) {L : ℝ} (hL : 0 < L) :
    ∃ δ > 0, ∀ (t : Vec m p → Vec m p), (∀ x, IsBest (lowRank d) x (t x)) →
      ∀ (T : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) (v : ℝ), 0 < v →
        T.rank ≤ d → lam T (d - 1) < L * v → 0 ≤ Q →
        ENNReal.ofReal ((d * (m + p - d) + δ) * v * wt Q) ≤ condRisk t T Q v := by
  obtain ⟨δ, hδ, hres⟩ := residual_bound hd hdm hdp √(2 * L)
  refine ⟨δ, hδ, fun t ht T Q v hv hT hlam hQ => ?_⟩
  by_cases hA : ‖Q - 1‖ ≤ 1 / 2
  swap
  · rw [wt, ite_eq_right hA, mul_zero, ENNReal.ofReal_zero]; exact bot_le
  rw [wt, ite_eq_left hA]
  obtain ⟨hQ1, hQ2⟩ := norm_near (by omega) hA
  have hQ0 : 0 < ‖Q‖ := by linarith
  set R := CFC.sqrt Q with hR
  have hRd := root_det hQ (isUnit_det_of_near hA)
  have hRn := norm_root_sq hQ
  rw [← hR] at hRd hRn
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have hss : √v ^ 2 = v := Real.sq_sqrt hv.le
  -- the rescaled signal
  set Mv : Matrix (Fin m) (Fin p) ℝ := T * ((√v)⁻¹ • R) with hMv
  have hMr : Mv.rank ≤ d := (Matrix.rank_mul_le_left _ _).trans hT
  have hMs : sing Mv (d - 1) ≤ √(2 * L) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := pow_le_pow_left₀ (sing_nonneg _ _) (sing_mul_le T ((√v)⁻¹ • R) (d - 1)) 2
    refine h1.trans ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, mul_pow, mul_pow, inv_pow, hss, sing_sq,
      hRn]
    have h2 : lam T (d - 1) * v⁻¹ ≤ L := by
      rw [← div_eq_mul_inv, div_le_iff₀ hv]; exact hlam.le
    calc lam T (d - 1) * (v⁻¹ * ‖Q‖) = (lam T (d - 1) * v⁻¹) * ‖Q‖ := by ring
      _ ≤ L * 2 := mul_le_mul h2 hQ2 (norm_nonneg _) hL.le
      _ = 2 * L := mul_comm _ _
  have hscale : √v • ofM Mv = ofM (T * R) := by
    have : toM (√v • ofM Mv) = T * R := by
      rw [toM_smul, toM_ofM, hMv, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    simpa using congrArg ofM this
  -- the rescaled truncation is again a truncation
  set t' : Vec m p → Vec m p := fun x => (√v)⁻¹ • t (√v • x) with ht'
  have hbest : ∀ x, IsBest (lowRank d) x (t' x) := by
    intro x
    have h := (ht (√v • x)).smul (inv_pos.2 hs)
    rwa [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at h
  have h1 := hres Mv hMr hMs t' hbest
  have hk : (0 : ℝ) ≤ d * (m + p - d) := by
    have : (d : ℝ) ≤ m := by exact_mod_cast hdm.le
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ m + p - d := by linarith
    positivity
  have hint : Integrable (fun x => ‖t' (ofM Mv + x) - ofM Mv‖ ^ 2) (stdGaussian (Vec m p)) := by
    by_contra hn
    rw [integral_undef hn] at h1
    linarith
  -- pointwise comparison
  have hpt : ∀ g : Vec m p, v * ‖Q‖⁻¹ * ‖t' (ofM Mv + g) - ofM Mv‖ ^ 2
      ≤ ‖lr (1 : Matrix (Fin m) (Fin m) ℝ) R⁻¹ (t (ofM (T * R) + √v • g) - ofM (T * R))‖ ^ 2 := by
    intro g
    set y := t (ofM (T * R) + √v • g) - ofM (T * R) with hy
    have e1 : t' (ofM Mv + g) - ofM Mv = (√v)⁻¹ • y := by
      have e2 : ofM Mv = (√v)⁻¹ • ofM (T * R) := by
        rw [← hscale, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      rw [ht', hy, smul_sub, ← e2]
      simp only [smul_add, hscale]
    have e3 : ‖y‖ ^ 2 ≤ ‖lr (1 : Matrix (Fin m) (Fin m) ℝ) R⁻¹ y‖ ^ 2 * ‖Q‖ := by
      have h2 := frobSq_mul_le (toM y * R⁻¹) R
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hRd, Matrix.mul_one, hRn] at h2
      rw [norm_sq_eq, norm_sq_eq, toM_lr, Matrix.one_mul]
      exact h2
    rw [e1, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hs.le, inv_pow, hss]
    calc v * ‖Q‖⁻¹ * (v⁻¹ * ‖y‖ ^ 2) = ‖y‖ ^ 2 / ‖Q‖ := by field_simp
      _ ≤ _ := (div_le_iff₀ hQ0).2 e3
  calc ENNReal.ofReal ((d * (m + p - d) + δ) * v * ‖Q‖⁻¹)
      ≤ ENNReal.ofReal (∫ x, v * ‖Q‖⁻¹ * ‖t' (ofM Mv + x) - ofM Mv‖ ^ 2
          ∂(stdGaussian (Vec m p))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul]
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ v * ‖Q‖⁻¹)
        linarith
    _ = ∫⁻ x, ENNReal.ofReal (v * ‖Q‖⁻¹ * ‖t' (ofM Mv + x) - ofM Mv‖ ^ 2)
          ∂(stdGaussian (Vec m p)) :=
        ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
          (Eventually.of_forall fun _ => by positivity)
    _ ≤ condRisk t T Q v := lintegral_mono fun g => ENNReal.ofReal_le_ofReal (hpt g)

/-! ### The Gram matrix tends to the identity -/

lemma integral_inner_mul (u w : EuclideanSpace ℝ (Fin p)) :
    ∫ x, ⟪u, x⟫ * ⟪w, x⟫ ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) = ⟪u, w⟫ := by
  have iu := (memLp_inner u).integrable_sq
  have iw := (memLp_inner w).integrable_sq
  have is := (memLp_inner (u + w)).integrable_sq
  have e : ∀ x : EuclideanSpace ℝ (Fin p),
      ⟪u, x⟫ * ⟪w, x⟫ = 2⁻¹ * (⟪u + w, x⟫ ^ 2 - ⟪u, x⟫ ^ 2 - ⟪w, x⟫ ^ 2) := by
    intro x; rw [inner_add_left]; ring
  have isu : Integrable (fun x : EuclideanSpace ℝ (Fin p) => ⟪u + w, x⟫ ^ 2 - ⟪u, x⟫ ^ 2)
      (stdGaussian _) := is.sub iu
  simp only [e]
  rw [integral_const_mul, integral_sub isu iw, integral_sub is iu, integral_inner_sq,
    integral_inner_sq, integral_inner_sq, @norm_add_sq_real]
  ring

lemma integral_coord_mul (i j : Fin p) :
    ∫ x, x i * x j ∂(stdGaussian (EuclideanSpace ℝ (Fin p)))
      = (1 : Matrix (Fin p) (Fin p) ℝ) i j := by
  have h := integral_inner_mul (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1)
  simpa [EuclideanSpace.inner_single_left, Matrix.one_apply, eq_comm] using h

lemma memLp_coord_mul (i j : Fin p) :
    MemLp (fun x : EuclideanSpace ℝ (Fin p) => x i * x j) 2 (stdGaussian _) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h4 : Integrable (fun x : EuclideanSpace ℝ (Fin p) => ‖x‖ ^ 4) (stdGaussian _) :=
    (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin p))) 4 (by simp)).integrable_norm_pow
      (by norm_num)
  refine h4.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  have hi : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun q => x q ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hj : x j ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun q => x q ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
  calc x i ^ 2 * x j ^ 2 ≤ ‖x‖ ^ 2 * ‖x‖ ^ 2 := mul_le_mul hi hj (sq_nonneg _) (sq_nonneg _)
    _ = ‖x‖ ^ 4 := by ring

lemma gramOf_apply (z : Fin n → EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    gramOf z i j = ∑ k, (n : ℝ)⁻¹ * (z k i * z k j) := by
  simp only [gramOf, gram, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, dataM,
    Matrix.of_apply, smul_eq_mul, Finset.mul_sum]

/-- The fourth-moment constant of the Gram matrix. -/
noncomputable def gramVar (p : ℕ) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin p, ∫ x, (x i * x j) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin p)))

lemma gramVar_nonneg (p : ℕ) : 0 ≤ gramVar p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

lemma memLp_gramOf (i j : Fin p) :
    MemLp (fun z : Fin n → EuclideanSpace ℝ (Fin p) => gramOf z i j) 2 (rows n p) := by
  simp only [gramOf_apply]
  refine memLp_finsetSum _ fun k _ => ?_
  exact ((memLp_coord_mul i j).const_mul (n : ℝ)⁻¹).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin p))) k)

lemma integral_gramOf (hn : 0 < n) (i j : Fin p) :
    ∫ z, gramOf z i j ∂(rows n p) = (1 : Matrix (Fin p) (Fin p) ℝ) i j := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [gramOf_apply]
  have hi : ∀ k : Fin n, Integrable
      (fun z : Fin n → EuclideanSpace ℝ (Fin p) => (n : ℝ)⁻¹ * (z k i * z k j)) (rows n p) :=
    fun k => (((memLp_coord_mul i j).const_mul (n : ℝ)⁻¹).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin p))) k)
      ).integrable one_le_two
  have h : ∀ k : Fin n, ∫ z, (n : ℝ)⁻¹ * (z k i * z k j) ∂(rows n p)
      = (n : ℝ)⁻¹ * (1 : Matrix (Fin p) (Fin p) ℝ) i j := by
    intro k
    rw [integral_const_mul, ← integral_coord_mul i j, rows]
    congr 1
    exact integral_comp_eval (μ := fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin p)))
      (i := k) (f := fun x => x i * x j) (by fun_prop)
  rw [integral_finsetSum _ fun k _ => hi k, Finset.sum_congr rfl fun k _ => h k]
  simp [hn']

/-- `E (Q_n - I)_{ij}² ≤ E (x_i x_j)² / n`. -/
lemma gramOf_var (hn : 0 < n) (i j : Fin p) :
    ∫ z, (gramOf z i j - (1 : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2 ∂(rows n p)
      ≤ (∫ x, (x i * x j) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin p)))) / n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h1 := variance_eq_integral (μ := rows n p) (memLp_gramOf (n := n) i j).aemeasurable
  rw [integral_gramOf hn] at h1
  rw [← h1]
  have hX : ∀ _k : Fin n, MemLp (fun x : EuclideanSpace ℝ (Fin p) => (n : ℝ)⁻¹ * (x i * x j)) 2
      (stdGaussian _) := fun _ => (memLp_coord_mul i j).const_mul _
  have h2 := variance_sum_pi (μ := fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin p))) hX
  have e : (fun z : Fin n → EuclideanSpace ℝ (Fin p) => gramOf z i j)
      = ∑ k, fun z : Fin n → EuclideanSpace ℝ (Fin p) => (n : ℝ)⁻¹ * (z k i * z k j) := by
    funext z; rw [gramOf_apply, Finset.sum_apply]
  rw [e, rows, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    variance_const_mul]
  have h3 := variance_le_expectation_sq (μ := stdGaussian (EuclideanSpace ℝ (Fin p)))
    (X := fun x => x i * x j) (by fun_prop)
  have h4 : (n : ℝ) * ((n : ℝ)⁻¹ ^ 2 * Var[fun x => x i * x j;
      stdGaussian (EuclideanSpace ℝ (Fin p))])
      = Var[fun x => x i * x j; stdGaussian (EuclideanSpace ℝ (Fin p))] / n := by
    field_simp
  rw [h4]
  exact div_le_div_of_nonneg_right h3 (Nat.cast_nonneg _)

lemma continuous_gramOf :
    Continuous (gramOf : (Fin n → EuclideanSpace ℝ (Fin p)) → Matrix (Fin p) (Fin p) ℝ) := by
  refine continuous_matrix fun i j => ?_
  simp only [gramOf_apply]
  fun_prop

lemma measurable_wt_gramOf :
    Measurable fun z : Fin n → EuclideanSpace ℝ (Fin p) => wt (gramOf z) := by
  have h1 : Continuous fun z : Fin n → EuclideanSpace ℝ (Fin p) => ‖gramOf z - 1‖ :=
    (continuous_gramOf.sub continuous_const).norm
  have h2 : Continuous fun z : Fin n → EuclideanSpace ℝ (Fin p) => ‖gramOf z‖ :=
    continuous_gramOf.norm
  unfold wt
  exact Measurable.ite (measurableSet_le h1.measurable measurable_const) h2.measurable.inv
    measurable_const

lemma wt_near_one (hp : 0 < p) (Q : Matrix (Fin p) (Fin p) ℝ) : |wt Q - 1| ≤ 2 * ‖Q - 1‖ := by
  by_cases h : ‖Q - 1‖ ≤ 1 / 2
  · rw [wt, ite_eq_left h]
    obtain ⟨h1, -⟩ := norm_near hp h
    have h0 : 0 < ‖Q‖ := by linarith
    have h2 := abs_norm_sub_norm_le Q (1 : Matrix (Fin p) (Fin p) ℝ)
    rw [norm_one_eq hp] at h2
    have e : ‖Q‖⁻¹ - 1 = -(‖Q‖ - 1) / ‖Q‖ := by field_simp; ring
    rw [e, abs_div, abs_neg, abs_of_pos h0, div_le_iff₀ h0]
    nlinarith [norm_nonneg (Q - 1)]
  · rw [wt, ite_eq_right h]
    push Not at h
    norm_num
    linarith

/-- The mean weight, which does not depend on `T`. -/
noncomputable def meanWt (p n : ℕ) : ℝ := ∫ z, wt (gramOf z) ∂(rows n p)

lemma wt_bounds (hp : 0 < p) (Q : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ wt Q ∧ wt Q ≤ 2 := by
  by_cases h : ‖Q - 1‖ ≤ 1 / 2
  · rw [wt, ite_eq_left h]
    obtain ⟨h1, -⟩ := norm_near hp h
    refine ⟨inv_nonneg.2 (norm_nonneg _), ?_⟩
    calc ‖Q‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 2 := by norm_num
  · rw [wt, ite_eq_right h]; norm_num

lemma integrable_wt (hp : 0 < p) :
    Integrable (fun z : Fin n → EuclideanSpace ℝ (Fin p) => wt (gramOf z)) (rows n p) := by
  refine Integrable.mono' (integrable_const 2) measurable_wt_gramOf.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  obtain ⟨h1, h2⟩ := wt_bounds hp (gramOf z)
  rwa [Real.norm_of_nonneg h1]

lemma meanWt_near (hp : 0 < p) (hn : 0 < n) : |meanWt p n - 1| ≤ (1 + gramVar p) * (√n)⁻¹ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hss : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  have hF : ∀ i j, Integrable (fun z : Fin n → EuclideanSpace ℝ (Fin p) =>
      (gramOf z i j - (1 : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2) (rows n p) := fun i j =>
    ((memLp_gramOf i j).sub (memLp_const _)).integrable_sq
  have hS : Integrable (fun z : Fin n → EuclideanSpace ℝ (Fin p) =>
      ∑ i, ∑ j, (gramOf z i j - (1 : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2) (rows n p) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hF i j
  have hE : ∫ z, ∑ i, ∑ j, (gramOf z i j - (1 : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2 ∂(rows n p)
      ≤ gramVar p / n := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hF i j, gramVar,
      Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hF i j, Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => gramOf_var hn i j
  have hpt : ∀ z : Fin n → EuclideanSpace ℝ (Fin p), |wt (gramOf z) - 1|
      ≤ (√n)⁻¹ + √n * ∑ i, ∑ j, (gramOf z i j - (1 : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2 := by
    intro z
    refine (wt_near_one hp _).trans ?_
    have h1 : ‖gramOf z - 1‖ ^ 2
        ≤ ∑ i, ∑ j, (gramOf z i j - (1 : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2 :=
      opNorm_sq_le_frobSq _
    have h2 := mul_le_mul_of_nonneg_left h1 hs.le
    have h3 : 0 ≤ (√(n : ℝ))⁻¹ * (√n * ‖gramOf z - 1‖ - 1) ^ 2 := by positivity
    have h4 : (√(n : ℝ))⁻¹ * (√n * ‖gramOf z - 1‖ - 1) ^ 2
        = √n * ‖gramOf z - 1‖ ^ 2 - 2 * ‖gramOf z - 1‖ + (√n)⁻¹ := by field_simp; ring
    linarith
  have hsub : meanWt p n - 1 = ∫ z, (wt (gramOf z) - 1) ∂(rows n p) := by
    rw [integral_sub (integrable_wt hp) (integrable_const _)]; simp [meanWt]
  rw [hsub]
  have hR : Integrable (fun z : Fin n → EuclideanSpace ℝ (Fin p) => (√n)⁻¹
      + √n * ∑ i, ∑ j, (gramOf z i j - (1 : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2) (rows n p) :=
    (integrable_const _).add (hS.const_mul _)
  refine (abs_integral_le_integral_abs).trans ((integral_mono
    ((integrable_wt hp).sub (integrable_const _)).abs hR hpt).trans ?_)
  rw [integral_add (integrable_const _) (hS.const_mul _), integral_const_mul]
  have h5 := mul_le_mul_of_nonneg_left hE hs.le
  have h6 : √(n : ℝ) * (gramVar p / n) = gramVar p * (√n)⁻¹ := by
    nth_rewrite 2 [← hss]; field_simp
  rw [h6] at h5
  simp only [integral_const, probReal_univ, one_smul]
  linarith

/-- `E[1 / ‖Q_n‖]` on the event tends to one. -/
theorem tendsto_meanWt (hp : 0 < p) : Tendsto (meanWt p) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (1 + gramVar p) * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using h2.const_mul (1 + gramVar p)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.dist_eq]
  exact meanWt_near hp hn

/-! ### Regime 3 -/

/-- **Regime 3 of the proof of Proposition 4.3.**  If `λ_d(T) < L v` then
`r_n(T) ≥ (d (m + p - d) + δ) w_n v`, where `δ > 0` and `w_n → 1` do not depend on `T`. -/
theorem noise_scale_bound {d : ℕ} (hd : 1 ≤ d) (hdm : d < m) (hdp : d < p) {L : ℝ} (hL : 0 < L) :
    ∃ δ > 0, ∀ (t : Vec m p → Vec m p), (∀ x, IsBest (lowRank d) x (t x)) →
      ∀ (T : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) (v : ℝ), 0 < v →
        T.rank ≤ d → lam T (d - 1) < L * v →
        ENNReal.ofReal ((d * (m + p - d) + δ) * meanWt p n * v) ≤ expRisk t T n v := by
  obtain ⟨δ, hδ, h⟩ := condRisk_ge hd hdm hdp hL
  have hp : 0 < p := by omega
  refine ⟨δ, hδ, fun t ht T n v hv hT hlam => ?_⟩
  have hk : (0 : ℝ) ≤ d * (m + p - d) + δ := by
    have h1 : (d : ℝ) ≤ m := by exact_mod_cast hdm.le
    have h2 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ m + p - d := by linarith
    positivity
  calc ENNReal.ofReal ((d * (m + p - d) + δ) * meanWt p n * v)
      = ENNReal.ofReal (∫ z, (d * (m + p - d) + δ) * v * wt (gramOf z) ∂(rows n p)) := by
        rw [integral_const_mul, ← meanWt]; congr 1; ring
    _ = ∫⁻ z, ENNReal.ofReal ((d * (m + p - d) + δ) * v * wt (gramOf z)) ∂(rows n p) :=
        ofReal_integral_eq_lintegral_ofReal ((integrable_wt hp).const_mul _)
          (Eventually.of_forall fun z => mul_nonneg (mul_nonneg hk hv.le) (wt_bounds hp _).1)
    _ ≤ expRisk t T n v := lintegral_mono fun z => h t ht T _ v hv hT hlam (gramOf_nonneg z)

end JepaIsotropy
