import JepaIsotropy.RiskExpansion
import JepaIsotropy.Threshold

/-!
# The expansion of `r_n(T)` (Lemma C.3)

Part 2 of Lemma C.1 is applied at `M = T Q^{1/2}` and averaged over the sample Gram matrix with the
moments of Lemma C.2.  The two lemmas enter through `WeightedBound` and `GramMoments`.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder

variable {m p n d : ℕ}

/-- The statement of Part 2 of Lemma C.1 with the constant `C`. -/
def WeightedBound (m p d : ℕ) (C : ℝ) : Prop :=
  ∀ (M : Matrix (Fin m) (Fin p) ℝ) Md Pu Pv κ, M.rank = d → PInv d M Md Pu Pv κ →
    ∀ (R : Matrix (Fin p) (Fin p) ℝ) (v : ℝ), 0 < v →
    ∀ t : Vec m p → Vec m p, (∀ x, IsBest (lowRank d) x (t x)) →
      Integrable (fun g => ‖lr (1 : Matrix (Fin m) (Fin m) ℝ) R (t (ofM M + √v • g) - ofM M)‖ ^ 2)
        (stdGaussian (Vec m p)) ∧
      |∫ g, ‖lr (1 : Matrix (Fin m) (Fin m) ℝ) R (t (ofM M + √v • g) - ofM M)‖ ^ 2
            ∂(stdGaussian (Vec m p))
          - v * (d * (R * Rᵀ).trace + (m - d) * (R * Rᵀ * Pv).trace)
          - v ^ 2 * ((m - d) * ((p - d) * (R * Rᵀ * (Md * Mdᵀ)).trace
              + 2 * (R * Rᵀ * (1 - Pv)).trace * (Md * Mdᵀ).trace))|
        ≤ C * ‖R‖ ^ 2 * v ^ 3 * κ ^ 4

/-- The moments of Lemma C.2 that the expansion uses. -/
structure GramMoments (p d : ℕ) (C₁ C₂ : ℝ) (n₀ : ℕ) : Prop where
  pos : p < n₀
  unit : ∀ n ≥ n₀, ∀ᵐ z ∂(rows n p), IsUnit (gramOf z).det
  tr : ∀ n ≥ n₀, Integrable (fun z => ((gramOf z)⁻¹).trace) (rows n p) ∧
    ∫ z, ((gramOf z)⁻¹).trace ∂(rows n p) = n * p / (n - p - 1)
  tr_sub : ∀ n ≥ n₀,
    Integrable (fun z => (((emb p d)ᵀ * gramOf z * emb p d)⁻¹).trace) (rows n p) ∧
    ∫ z, (((emb p d)ᵀ * gramOf z * emb p d)⁻¹).trace ∂(rows n p) = n * d / (n - d - 1)
  one : ∀ n ≥ n₀, Integrable (fun z => ‖(gramOf z)⁻¹‖) (rows n p)
  cube : ∀ n ≥ n₀, Integrable (fun z => ‖(gramOf z)⁻¹‖ ^ 3) (rows n p) ∧
    ∫ z, ‖(gramOf z)⁻¹‖ ^ 3 ∂(rows n p) ≤ C₁
  second : ∀ n ≥ n₀,
    Integrable (fun z => ∑ i : Fin d, coef d ((p : ℝ) - d) (gramOf z) i) (rows n p) ∧
    |∫ z, ∑ i : Fin d, coef d ((p : ℝ) - d) (gramOf z) i ∂(rows n p) - 3 * (p - d) * d| ≤ C₂ / n

/-! ### One sample Gram matrix -/

/-- The loss for one sample Gram matrix, averaged over the noise. -/
noncomputable def meanLoss (t : Vec m p → Vec m p) (T : Matrix (Fin m) (Fin p) ℝ) (v : ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∫ g, ‖lr (1 : Matrix (Fin m) (Fin m) ℝ) (CFC.sqrt Q)⁻¹
    (t (ofM (T * CFC.sqrt Q) + √v • g) - ofM (T * CFC.sqrt Q))‖ ^ 2 ∂(stdGaussian (Vec m p))

lemma norm_root_inv_sq {Q S : Matrix (Fin p) (Fin p) ℝ} {V : Matrix (Fin p) (Fin d) ℝ}
    (h : Root Q S V) : ‖S⁻¹‖ ^ 2 = ‖Q⁻¹‖ := by
  rw [← h.inv_sq, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self,
    Matrix.conjTranspose_eq_transpose_of_trivial, h.inv_symm]

lemma trace_diag_sq (N : Matrix (Fin d) (Fin d) ℝ) {l : Fin d → ℝ} (hl : ∀ i, 0 < l i) :
    (N * (Matrix.diagonal (fun k => (√(l k))⁻¹) * Matrix.diagonal fun k => (√(l k))⁻¹)).trace
      = ∑ i, N i i * (l i)⁻¹ := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal, ← mul_inv, Real.mul_self_sqrt (hl i).le]

/-- Part 2 of Lemma C.1 at `M = T Q^{1/2}` with `Ω = Q⁻¹`. -/
theorem meanLoss_expansion {C : ℝ} (hC : 0 ≤ C) (hW : WeightedBound m p d C) (hdm : d ≤ m)
    (hdp : d ≤ p) {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x))
    {l : Fin d → ℝ} {s : ℝ} (hs : 0 < s) (hl : ∀ i, s ≤ l i) {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : 0 ≤ Q) (hu : IsUnit Q.det) {v : ℝ} (hv : 0 < v) :
    condRisk t (diagT m p l) Q v = ENNReal.ofReal (meanLoss t (diagT m p l) v Q) ∧
    |meanLoss t (diagT m p l) v Q
        - (v * (d * (Q⁻¹).trace + (m - d) * (((emb p d)ᵀ * Q * emb p d)⁻¹).trace)
          + v ^ 2 * (m - d) * ∑ i, coef d ((p : ℝ) - d) Q i * (l i)⁻¹)|
      ≤ C * v ^ 3 / s ^ 2 * ‖Q⁻¹‖ ^ 3 := by
  have hlp : ∀ i, 0 < l i := fun i => hs.trans_le (hl i)
  have hr := root_sqrt (d := d) hQ hu hdp
  set S := CFC.sqrt Q with hS
  set Di : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun k => (√(l k))⁻¹ with hDi
  have hD : Matrix.diagonal (fun k => √(l k)) * Di = 1 := by
    rw [hDi, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext k
    exact mul_inv_cancel₀ (Real.sqrt_pos.2 (hlp k)).ne'
  have hDt : Diᵀ = Di := Matrix.diagonal_transpose _
  have hDn : ‖Di‖ ≤ (√s)⁻¹ := by
    rw [hDi, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (Real.sqrt_pos.2 hs) (Real.sqrt_le_sqrt (hl k))
  have hP := hr.pInv (emb_orth hdm) hD hDt hDn (le_refl ‖S⁻¹‖)
  rw [← diagT_eq] at hP
  have hrank : (diagT m p l * S).rank = d := by
    refine le_antisymm ((Matrix.rank_mul_le_left _ _).trans (rank_diagT_le l)) ?_
    have h1 := hP.rk
    rw [← hP.hv] at h1
    exact h1.trans (Matrix.rank_mul_le_right _ _)
  obtain ⟨hint, hb⟩ := hW _ _ _ _ _ hrank hP S⁻¹ v hv t ht
  refine ⟨?_, ?_⟩
  · unfold condRisk meanLoss
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun g => sq_nonneg _)).symm
  have e1 := hr.trace_inv
  have e2 := hr.trace_proj
  have e3 := hr.trace_md (emb_orth hdm) hDt
  have e4 := hr.trace_omega_md (emb_orth hdm) hDt
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, e1, e2, e3, e4, hDi, trace_diag_sq _ hlp,
    trace_diag_sq _ hlp] at hb
  have e5 : ((√s)⁻¹ * ‖S⁻¹‖) ^ 4 = ‖Q⁻¹‖ ^ 2 / s ^ 2 := by
    rw [← norm_root_inv_sq hr, mul_pow, inv_pow]
    have : √s ^ 4 = s ^ 2 := by
      calc √s ^ 4 = (√s ^ 2) ^ 2 := by ring
        _ = s ^ 2 := by rw [Real.sq_sqrt hs.le]
    rw [this]; ring
  rw [e5, norm_root_inv_sq hr] at hb
  set N := ((emb p d)ᵀ * Q * emb p d)⁻¹ with hN
  have e6 : ∑ i, coef d ((p : ℝ) - d) Q i * (l i)⁻¹
      = (p - d) * ∑ i, (N * N) i i * (l i)⁻¹
        + 2 * ((Q⁻¹).trace - N.trace) * ∑ i, N i i * (l i)⁻¹ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [coef, ← hN]; ring
  rw [e6]
  refine le_trans (le_of_eq ?_) (hb.trans (le_of_eq ?_))
  · unfold meanLoss
    congr 1
    rw [← hS]
    ring
  · ring

/-- A bound that needs no lower bound on the spectrum. -/
lemma condRisk_le {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x))
    {T : Matrix (Fin m) (Fin p) ℝ} (hT : T.rank ≤ d) {Q : Matrix (Fin p) (Fin p) ℝ}
    (hr : Root Q (CFC.sqrt Q) (emb p d)) {v : ℝ} (hv : 0 < v) :
    condRisk t T Q v ≤ ENNReal.ofReal (‖Q⁻¹‖
      * (4 * v * ∫ g : Vec m p, ‖g‖ ^ 2 ∂(stdGaussian (Vec m p)))) := by
  set S := CFC.sqrt Q with hS
  have hpt : ∀ g : Vec m p, ‖lr (1 : Matrix (Fin m) (Fin m) ℝ) S⁻¹
      (t (ofM (T * S) + √v • g) - ofM (T * S))‖ ^ 2 ≤ ‖Q⁻¹‖ * (4 * v) * ‖g‖ ^ 2 := by
    intro g
    set M := ofM (T * S) with hM
    have h1 := (ht (M + √v • g)).2 M
      (ofM_mem ((Matrix.rank_mul_le_left _ _).trans hT))
    rw [add_sub_cancel_left] at h1
    have h2 : ‖t (M + √v • g) - M‖ ≤ 2 * ‖√v • g‖ := by
      have e : t (M + √v • g) - M = √v • g - (M + √v • g - t (M + √v • g)) := by abel
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith)
    have h3 : ‖lr (1 : Matrix (Fin m) (Fin m) ℝ) S⁻¹ (t (M + √v • g) - M)‖
        ≤ ‖t (M + √v • g) - M‖ * ‖S⁻¹‖ := by
      have h4 := fn_mul_right (toM (t (M + √v • g) - M)) S⁻¹
      have e : lr (1 : Matrix (Fin m) (Fin m) ℝ) S⁻¹ (t (M + √v • g) - M)
          = ofM (toM (t (M + √v • g) - M) * S⁻¹) := by
        have : toM (lr (1 : Matrix (Fin m) (Fin m) ℝ) S⁻¹ (t (M + √v • g) - M))
            = toM (t (M + √v • g) - M) * S⁻¹ := by rw [toM_lr, Matrix.one_mul]
        exact congrArg ofM this
      rw [e]; exact h4
    have h5 : ‖√v • g‖ ^ 2 = v * ‖g‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg v), Real.sq_sqrt hv.le]
    calc _ ≤ (‖t (M + √v • g) - M‖ * ‖S⁻¹‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ ≤ ((2 * ‖√v • g‖) * ‖S⁻¹‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) 2
      _ = ‖S⁻¹‖ ^ 2 * 4 * ‖√v • g‖ ^ 2 := by ring
      _ = _ := by rw [h5, norm_root_inv_sq hr]; ring
  have hi : Integrable (fun g : Vec m p => ‖Q⁻¹‖ * (4 * v) * ‖g‖ ^ 2) (stdGaussian (Vec m p)) :=
    integrable_norm_sq.const_mul _
  calc condRisk t T Q v
      ≤ ∫⁻ g : Vec m p, ENNReal.ofReal (‖Q⁻¹‖ * (4 * v) * ‖g‖ ^ 2) ∂(stdGaussian (Vec m p)) :=
        lintegral_mono fun g => ENNReal.ofReal_le_ofReal (hpt g)
    _ = ENNReal.ofReal (∫ g : Vec m p, ‖Q⁻¹‖ * (4 * v) * ‖g‖ ^ 2 ∂(stdGaussian (Vec m p))) :=
        (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun g => by positivity)).symm
    _ = _ := by rw [integral_const_mul, mul_assoc]

/-! ### The average over the sample -/

/-- A lower integral between two integrable functions; no measurability of `φ` is needed. -/
lemma lintegral_near {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ENNReal}
    {φ G B : α → ℝ} (hf : ∀ᵐ z ∂μ, f z = ENNReal.ofReal (φ z)) (hφ : ∀ z, 0 ≤ φ z)
    (hG : Integrable G μ) (hB : Integrable B μ) (h : ∀ᵐ z ∂μ, |φ z - G z| ≤ B z) :
    ∫⁻ z, f z ∂μ ≠ ⊤ ∧ |(∫⁻ z, f z ∂μ).toReal - ∫ z, G z ∂μ| ≤ ∫ z, B z ∂μ := by
  have hsum : Integrable (fun z => G z + B z) μ := hG.add hB
  have hsub : Integrable (fun z => G z - B z) μ := hG.sub hB
  have h0 : 0 ≤ᵐ[μ] fun z => G z + B z := by
    filter_upwards [h] with z hz
    have := (abs_le.1 hz).2
    have := hφ z
    simp only [Pi.zero_apply]; linarith
  have hup : ∫⁻ z, f z ∂μ ≤ ENNReal.ofReal (∫ z, (G z + B z) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsum h0]
    refine lintegral_mono_ae ?_
    filter_upwards [h, hf] with z hz hfz
    rw [hfz]
    refine ENNReal.ofReal_le_ofReal ?_
    have := (abs_le.1 hz).2
    linarith
  have hfin : ∫⁻ z, f z ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  have hlow : ∫ z, (G z - B z) ∂μ ≤ (∫⁻ z, f z ∂μ).toReal := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hsub]
    refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono hfin ?_)
    refine lintegral_mono_ae ?_
    filter_upwards [h, hf] with z hz hfz
    rw [hfz]
    refine ENNReal.ofReal_le_ofReal ?_
    have := (abs_le.1 hz).1
    linarith
  have hup' : (∫⁻ z, f z ∂μ).toReal ≤ ∫ z, (G z + B z) ∂μ := by
    have h1 : 0 ≤ ∫ z, (G z + B z) ∂μ := integral_nonneg_of_ae h0
    calc _ ≤ (ENNReal.ofReal (∫ z, (G z + B z) ∂μ)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
      _ = _ := ENNReal.toReal_ofReal h1
  rw [integral_add hG hB] at hup'
  rw [integral_sub hG hB] at hlow
  exact ⟨hfin, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-! #### The coefficient `coef` -/

lemma measurable_gramOf_entry (i j : Fin p) :
    Measurable fun z : Fin n → EuclideanSpace ℝ (Fin p) => gramOf z i j := by
  have : Continuous fun z : Fin n → EuclideanSpace ℝ (Fin p) => gramOf z i j := by
    simp only [gramOf, gram, dataM, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply]
    fun_prop
  exact this.measurable

lemma measurable_inv_entry {α : Type*} [MeasurableSpace α] {q : ℕ}
    {A : α → Matrix (Fin q) (Fin q) ℝ} (hA : ∀ i j, Measurable fun x => A x i j) (i j : Fin q) :
    Measurable fun x => (A x)⁻¹ i j := by
  have hdet : ∀ B : α → Matrix (Fin q) (Fin q) ℝ, (∀ i j, Measurable fun x => B x i j) →
      Measurable fun x => (B x).det := by
    intro B hB
    simp only [Matrix.det_apply]
    exact Finset.measurable_fun_sum _ fun σ _ =>
      (Finset.measurable_fun_prod _ fun k _ => hB _ _).const_smul _
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  refine (hdet A hA).inv.mul ?_
  simp only [Matrix.adjugate_apply]
  refine hdet _ fun a c => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact measurable_const
  · exact hA a c

lemma measurable_coef (h : d ≤ p) (b : ℝ) (i : Fin d) :
    Measurable fun z : Fin n → EuclideanSpace ℝ (Fin p) => coef d b (gramOf z) i := by
  have h1 : ∀ a c, Measurable fun z : Fin n → EuclideanSpace ℝ (Fin p) =>
      (((emb p d)ᵀ * gramOf z * emb p d)⁻¹ : Matrix (Fin d) (Fin d) ℝ) a c :=
    measurable_inv_entry fun a c => by
      simp only [block_eq h, Matrix.submatrix_apply]
      exact measurable_gramOf_entry _ _
  have h2 : ∀ a c, Measurable fun z : Fin n → EuclideanSpace ℝ (Fin p) =>
      ((gramOf z)⁻¹ : Matrix (Fin p) (Fin p) ℝ) a c :=
    measurable_inv_entry measurable_gramOf_entry
  simp only [coef, Matrix.mul_apply, Matrix.trace, Matrix.diag_apply]
  refine ((Finset.measurable_fun_sum _ fun k _ => (h1 i k).mul (h1 k i)).const_mul b).add ?_
  exact ((((Finset.measurable_fun_sum _ fun k _ => h2 k k).sub
    (Finset.measurable_fun_sum _ fun k _ => h1 k k)).const_mul 2)).mul (h1 i i)

lemma coef_nonneg {b : ℝ} (hb : 0 ≤ b) {Q S : Matrix (Fin p) (Fin p) ℝ}
    (h : Root Q S (emb p d)) (i : Fin d) : 0 ≤ coef d b Q i := by
  have hs := h.block_symm
  have hbi := h.block_inv
  have ht1 := h.trace_inv
  have ht2 := h.trace_proj
  have hP := h.pInv (m := d) (U := 1) (D := 1) (Di := 1) (by simp) (by simp) (by simp) le_rfl le_rfl
  simp only [coef]
  set N := ((emb p d)ᵀ * Q * emb p d)⁻¹ with hN
  set Pv := S * emb p d * N * (emb p d)ᵀ * S with hPv
  have n1 : 0 ≤ (N * N) i i := by
    rw [Matrix.mul_apply]
    refine Finset.sum_nonneg fun k _ => ?_
    have : N k i = N i k := by conv_lhs => rw [← hs, Matrix.transpose_apply]
    rw [this]; exact mul_self_nonneg _
  have n2 : 0 ≤ N i i := by
    have e : N = (S * emb p d * N)ᵀ * (S * emb p d * N) := by
      have e1 : (S * emb p d * N)ᵀ * (S * emb p d * N)
          = N * ((emb p d)ᵀ * (S * S) * emb p d * N) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, hs, h.symm]; simp only [Matrix.mul_assoc]
      rw [e1, h.sq, hbi, Matrix.mul_one]
    rw [e, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have n3 : 0 ≤ (Q⁻¹).trace - N.trace := by
    have hc := hP.pv.compl
    have e : (Q⁻¹).trace - N.trace = (((1 - Pv) * S⁻¹)ᵀ * ((1 - Pv) * S⁻¹)).trace := by
      rw [← ht1, ← ht2, ← Matrix.trace_sub]
      have e1 : ((1 - Pv) * S⁻¹)ᵀ * ((1 - Pv) * S⁻¹) = (S⁻¹)ᵀ * ((1 - Pv) * (1 - Pv) * S⁻¹) := by
        rw [Matrix.transpose_mul, hc.symm]; simp only [Matrix.mul_assoc]
      rw [e1, hc.idem, Matrix.trace_mul_comm, Matrix.mul_assoc (1 - Pv), Matrix.trace_mul_comm,
        Matrix.mul_sub, Matrix.mul_one]
    rw [e, Matrix.trace]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_nonneg fun a _ => mul_self_nonneg _
  positivity

section average

variable {C₁ C₂ : ℝ} {n₀ : ℕ}

lemma ae_root (hG : GramMoments p d C₁ C₂ n₀) (hdp : d ≤ p) (hn : n₀ ≤ n) :
    ∀ᵐ z ∂(rows n p), Root (gramOf z) (CFC.sqrt (gramOf z)) (emb p d) := by
  filter_upwards [hG.unit n hn] with z hz
  exact root_sqrt (gramOf_nonneg z) hz hdp

lemma integrable_coef (hG : GramMoments p d C₁ C₂ n₀) (hdp : d ≤ p) (hn : n₀ ≤ n) (i : Fin d) :
    Integrable (fun z => coef d ((p : ℝ) - d) (gramOf z) i) (rows n p) := by
  have hb : (0 : ℝ) ≤ p - d := sub_nonneg.2 (Nat.cast_le.2 hdp)
  refine (hG.second n hn).1.mono' (measurable_coef hdp _ i).aestronglyMeasurable ?_
  filter_upwards [ae_root hG hdp hn] with z hz
  rw [Real.norm_of_nonneg (coef_nonneg hb hz i)]
  exact Finset.single_le_sum (f := fun k => coef d ((p : ℝ) - d) (gramOf z) k)
    (fun k _ => coef_nonneg hb hz k) (Finset.mem_univ i)

/-- `A_n` of the paper, divided by `v`, times `v`. -/
noncomputable def meanA (m p d : ℕ) (σ : ℝ) (n : ℕ) : ℝ :=
  σ ^ 2 / n * (d * (n * p / (n - p - 1)) + (m - d) * (n * d / (n - d - 1)))

/-- `c_n` of the paper. -/
noncomputable def meanC (m p d : ℕ) (n : ℕ) : ℝ :=
  (m - d) / d * ∫ z, ∑ i : Fin d, coef d ((p : ℝ) - d) (gramOf z) i ∂(rows n p)

/-- **Lemma C.3**, with finiteness of the risk. -/
theorem value_expansion {C : ℝ} (hC : 0 ≤ C) (hW : WeightedBound m p d C)
    (hG : GramMoments p d C₁ C₂ n₀) (hd : 0 < d) (hdm : d ≤ m) (hdp : d ≤ p)
    {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x)) {σ : ℝ} (hσ : 0 < σ)
    (hn : n₀ ≤ n) {l : Fin d → ℝ} {s : ℝ} (hs : 0 < s) (hl : ∀ i, s ≤ l i) :
    |(expRisk t (diagT m p l) n (σ ^ 2 / n)).toReal - meanA m p d σ n
        - (σ ^ 2 / n) ^ 2 * meanC m p d n * ∑ i, (l i)⁻¹|
      ≤ (C * C₁) * (σ ^ 2 / n) ^ 3 / s ^ 2 := by
  have hn0 : (0 : ℝ) < n := by
    have := hG.pos
    exact_mod_cast (by omega : 0 < n)
  set v : ℝ := σ ^ 2 / n with hv
  have hv0 : 0 < v := by positivity
  have hcub := hG.cube n hn
  have i1 : Integrable (fun z => v * (d * ((gramOf z)⁻¹).trace
      + (m - d) * (((emb p d)ᵀ * gramOf z * emb p d)⁻¹).trace)) (rows n p) :=
    (((hG.tr n hn).1.const_mul _).add ((hG.tr_sub n hn).1.const_mul _)).const_mul _
  have i2 : ∀ i, Integrable (fun z => coef d ((p : ℝ) - d) (gramOf z) i * (l i)⁻¹) (rows n p) :=
    fun i => (integrable_coef hG hdp hn i).mul_const _
  have i3 : Integrable (fun z => v ^ 2 * (m - d)
      * ∑ i, coef d ((p : ℝ) - d) (gramOf z) i * (l i)⁻¹) (rows n p) :=
    (integrable_finsetSum _ fun i _ => i2 i).const_mul _
  have i4 : Integrable (fun z => C * v ^ 3 / s ^ 2 * ‖(gramOf z)⁻¹‖ ^ 3) (rows n p) :=
    hcub.1.const_mul _
  have key := lintegral_near (f := fun z => condRisk t (diagT m p l) (gramOf z) v)
    (φ := fun z => meanLoss t (diagT m p l) v (gramOf z))
    (by filter_upwards [hG.unit n hn] with z hz
        exact (meanLoss_expansion hC hW hdm hdp ht hs hl (gramOf_nonneg z) hz hv0).1)
    (fun z => integral_nonneg fun g => sq_nonneg _) (i1.add i3) i4
    (by filter_upwards [hG.unit n hn] with z hz
        exact (meanLoss_expansion hC hW hdm hdp ht hs hl (gramOf_nonneg z) hz hv0).2)
  have hcoef : ∀ i, ∫ z, coef d ((p : ℝ) - d) (gramOf z) i ∂(rows n p)
      = (∫ z, ∑ k : Fin d, coef d ((p : ℝ) - d) (gramOf z) k ∂(rows n p)) / d := by
    intro i
    rw [integral_finsetSum _ fun k _ => integrable_coef hG hdp hn k,
      Finset.sum_congr rfl fun k _ => integral_coef_eq hdp ((p : ℝ) - d) k i, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀]
    exact_mod_cast hd.ne'
  have hA : ∫ z, v * (d * ((gramOf z)⁻¹).trace
      + (m - d) * (((emb p d)ᵀ * gramOf z * emb p d)⁻¹).trace) ∂(rows n p) = meanA m p d σ n := by
    rw [integral_const_mul, integral_add ((hG.tr n hn).1.const_mul _)
      ((hG.tr_sub n hn).1.const_mul _), integral_const_mul, integral_const_mul, (hG.tr n hn).2,
      (hG.tr_sub n hn).2, meanA, ← hv]
  have hB : ∫ z, v ^ 2 * (m - d) * ∑ i, coef d ((p : ℝ) - d) (gramOf z) i * (l i)⁻¹ ∂(rows n p)
      = v ^ 2 * meanC m p d n * ∑ i, (l i)⁻¹ := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => i2 i]
    simp only [integral_mul_const, hcoef]
    rw [← Finset.mul_sum, meanC]; ring
  have h1 := key.2
  simp only [Pi.add_apply] at h1
  rw [integral_add i1 i3, hA, hB, integral_const_mul] at h1
  have h2 : (∫⁻ z, condRisk t (diagT m p l) (gramOf z) v ∂(rows n p))
      = expRisk t (diagT m p l) n v := rfl
  rw [h2] at h1
  rw [sub_sub]
  refine h1.trans ?_
  have h3 : 0 ≤ C * v ^ 3 / s ^ 2 := by positivity
  refine (mul_le_mul_of_nonneg_left hcub.2 h3).trans (le_of_eq ?_)
  ring

/-- The risk is finite for every target of rank at most `d`. -/
lemma expRisk_ne_top (hG : GramMoments p d C₁ C₂ n₀) (hdp : d ≤ p) {t : Vec m p → Vec m p}
    (ht : ∀ x, IsBest (lowRank d) x (t x)) (hn : n₀ ≤ n) {T : Matrix (Fin m) (Fin p) ℝ}
    (hT : T.rank ≤ d) {v : ℝ} (hv : 0 < v) : expRisk t T n v ≠ ⊤ := by
  have h1 : expRisk t T n v ≤ ∫⁻ z, ENNReal.ofReal (‖(gramOf z)⁻¹‖
      * (4 * v * ∫ g : Vec m p, ‖g‖ ^ 2 ∂(stdGaussian (Vec m p)))) ∂(rows n p) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_root hG hdp hn] with z hz
    exact condRisk_le ht hT hz hv
  have hi := (hG.one n hn).mul_const (4 * v * ∫ g : Vec m p, ‖g‖ ^ 2 ∂(stdGaussian (Vec m p)))
  have h0 : 0 ≤ ∫ g : Vec m p, ‖g‖ ^ 2 ∂(stdGaussian (Vec m p)) :=
    integral_nonneg fun g => sq_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => by positivity)] at h1
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1

/-- `c_n → 3 a_⊥ b_⊥`. -/
lemma tendsto_meanC (hG : GramMoments p d C₁ C₂ n₀) (hd : 0 < d) :
    Tendsto (meanC m p d) atTop (𝓝 (3 * (((m : ℝ) - d) * (p - d)))) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : Tendsto (fun n : ℕ => ∫ z, ∑ i : Fin d, coef d ((p : ℝ) - d) (gramOf z) i ∂(rows n p))
      atTop (𝓝 (3 * (p - d) * d)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_const_div_atTop_nhds_zero_nat C₂)
    filter_upwards [eventually_ge_atTop n₀] with n hn
    rw [Real.dist_eq]
    exact (hG.second n hn).2
  have h2 := h1.const_mul (((m : ℝ) - d) / d)
  have e : ((m : ℝ) - d) / d * (3 * (p - d) * d) = 3 * ((m - d) * (p - d)) := by field_simp
  rw [e] at h2
  exact h2

/-- `n A_n → d (m + p - d) σ²`. -/
lemma tendsto_meanA (m p d : ℕ) (σ : ℝ) :
    Tendsto (fun n : ℕ => n * meanA m p d σ n) atTop (𝓝 ((d * ((m : ℝ) + p - d)) * σ ^ 2)) := by
  have hr : ∀ q : ℕ, Tendsto (fun n : ℕ => (n : ℝ) * q / (n - q - 1)) atTop (𝓝 q) := by
    intro q
    have h1 : Tendsto (fun n : ℕ => (((q : ℝ) + 1) / n)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h2 : Tendsto (fun n : ℕ => (q : ℝ) / (1 - ((q : ℝ) + 1) / n)) atTop (𝓝 (q / (1 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub h1) (by norm_num)
    rw [sub_zero, div_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have e : 1 - ((q : ℝ) + 1) / n = (n - q - 1) / n := by field_simp; ring
    rw [e, div_div_eq_mul_div, mul_comm]
  have h := (((hr p).const_mul (d : ℝ)).add ((hr d).const_mul ((m : ℝ) - d))).const_mul (σ ^ 2)
  have e : σ ^ 2 * ((d : ℝ) * p + (m - d) * d) = (d * ((m : ℝ) + p - d)) * σ ^ 2 := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [meanA]; field_simp

/-- **Lemmas C.3 and C.5 in the form of `RegimeInputs`.**  Lemma C.4 enters as `hint`,
which `interior_gap` proves. -/
theorem regimeInputs {C : ℝ} (hC : 0 ≤ C) (hW : WeightedBound m p d C)
    (hG : GramMoments p d C₁ C₂ n₀) (hd : 0 < d) (hdm : d < m) (hdp : d < p)
    {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x)) {σ τ : ℝ} (hσ : 0 < σ)
    (hint : ∀ α, 0 < α → α < τ / d → ∃ N, ∀ n ≥ N, ∀ l ∈ Spectra d τ, (∀ i, α ≤ l i) →
      l ≠ (fun _ => τ / d) → (expRisk t (diagT m p fun _ : Fin d => τ / d) n (σ ^ 2 / n)).toReal
        < (expRisk t (diagT m p l) n (σ ^ 2 / n)).toReal) :
    RegimeInputs d τ σ (d * ((m : ℝ) + p - d)) (((m : ℝ) - d) * (p - d))
      (fun n l => (expRisk t (diagT m p l) n (σ ^ 2 / n)).toReal)
      (meanA m p d σ) (meanC m p d) (C * C₁) n₀ where
  expansion n hn l _ s hs hl := value_expansion hC hW hG hd hdm.le hdp.le ht hσ hn hs hl
  c_lim := tendsto_meanC hG hd
  A_lim := tendsto_meanA m p d σ
  interior := hint
  noise_scale L hL := by
    obtain ⟨δ, hδ, h⟩ := noise_scale_bound hd hdm hdp hL
    refine ⟨δ, hδ, fun n => if n₀ ≤ n then meanWt p n else 0, ?_, ?_⟩
    · refine (tendsto_meanWt (by omega : 0 < p)).congr' ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      rw [ite_eq_left hn]
    · intro n hn0 l hl ⟨i, hi⟩
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
      have hv : 0 < σ ^ 2 / (n : ℝ) := by positivity
      beta_reduce
      by_cases hn : n₀ ≤ n
      · rw [ite_eq_left hn, le_div_iff₀ hv]
        have h1 := h t ht (diagT m p l) n (σ ^ 2 / n) hv (rank_diagT_le l)
          ((lam_diagT_le hdm.le hl.1 i).trans_lt hi)
        have hfin := expRisk_ne_top hG hdp.le ht hn (rank_diagT_le (m := m) (p := p) l) hv
        exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 h1
      · rw [ite_eq_right hn, mul_zero]
        positivity

end average

end JepaIsotropy
