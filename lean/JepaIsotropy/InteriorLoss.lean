import JepaIsotropy.InteriorCore
import JepaIsotropy.Jets
import JepaIsotropy.ValueExpansion

/-!
# The averaged loss for one sample Gram matrix (Lemma C.4)

The targets `T = diag(μ₀ + √v b z u)` for `z ∈ [0, 1]` form a line through the flat target.
`meanLoss_interp` applies `ell_interp` to the expansion of the truncation error to order five.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder NNReal

variable {m p n d : ℕ}

/-- The `m × p` matrix with diagonal `y`. -/
def dD (m p : ℕ) {d : ℕ} (y : Fin d → ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  emb m d * Matrix.diagonal y * (emb p d)ᵀ

/-- The flat target with singular values `μ₀`. -/
abbrev flatT (m p d : ℕ) (μ₀ : ℝ) : Matrix (Fin m) (Fin p) ℝ := dD m p fun _ : Fin d => μ₀

lemma dD_add_smul (y u : Fin d → ℝ) (s : ℝ) :
    dD m p (fun i => y i + s * u i) = dD m p y + s • dD m p u := by
  have e : Matrix.diagonal (fun i => y i + s * u i)
      = Matrix.diagonal y + s • Matrix.diagonal u := by
    rw [← Matrix.diagonal_smul, Matrix.diagonal_add]; rfl
  rw [dD, e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma dD_sum (u : Fin d → ℝ) : dD m p u = ∑ i, u i • dD m p (Pi.single i (1 : ℝ)) := by
  have e : Matrix.diagonal u = ∑ i, u i • Matrix.diagonal (Pi.single i (1 : ℝ)) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
      Pi.single_apply]
    by_cases h : a = b <;> simp [h]
  simp only [dD]
  rw [e, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul]

lemma diagT_sq {y : Fin d → ℝ} (hy : ∀ i, 0 ≤ y i) :
    diagT m p (fun i => y i ^ 2) = dD m p y := by
  rw [diagT_eq, dD]
  congr 3; funext i; exact Real.sqrt_sq (hy i)

lemma rank_flatT {μ₀ : ℝ} (hμ : 0 ≤ μ₀) : (flatT m p d μ₀).rank ≤ d := by
  have h := rank_diagT_le (m := m) (p := p) (fun _ : Fin d => μ₀ ^ 2)
  rwa [diagT_sq (m := m) (p := p) (y := fun _ : Fin d => μ₀) (fun _ => hμ)] at h

lemma fn_dD_le {u : Fin d → ℝ} (hu : ∀ i, |u i| ≤ 1) :
    fn (dD m p u) ≤ fn (emb m d) * fn (emb p d)ᵀ := by
  have h1 : ‖(Matrix.diagonal u : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => hu i
  have h := fn_mul_mul (A := emb m d) (B := Matrix.diagonal u) (C := (emb p d)ᵀ) le_rfl h1 le_rfl
  rwa [mul_one] at h

/-! ### The truncation error at the centre -/

/-- The truncation error at the centre `M`, in units of the noise. -/
noncomputable def errW (t : Vec m p → Vec m p) (M : Matrix (Fin m) (Fin p) ℝ) (v : ℝ) (x : Vec m p) : Vec m p :=
  t (ofM M + √v • x) - ofM M

lemma errW_ae {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x))
    (M : Matrix (Fin m) (Fin p) ℝ) {v : ℝ} (hv : 0 < v) :
    errW t M v =ᵐ[stdGaussian (Vec m p)] errW (grad (lowRank d)) M v := by
  filter_upwards [ae_differentiable_shift d (ofM M) (Real.sqrt_pos.2 hv).ne'] with x hx
  simp only [errW]
  rw [(ht _).grad_eq hx]

lemma aesm_errW {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x))
    (M : Matrix (Fin m) (Fin p) ℝ) {v : ℝ} (hv : 0 < v) :
    AEStronglyMeasurable (errW t M v) (stdGaussian (Vec m p)) := by
  have h : Measurable (errW (grad (lowRank d)) M v) := by
    unfold errW
    exact ((measurable_grad _).comp (by fun_prop)).sub_const _
  exact h.aestronglyMeasurable.congr (errW_ae ht M hv).symm

/-- The truncation error is a polynomial map up to an error of order six. -/
lemma errW_jets (m p d : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (t : Vec m p → Vec m p),
    (∀ x, IsBest (lowRank d) x (t x)) → ∀ (M : Matrix (Fin m) (Fin p) ℝ) Md Pu Pv κ, M.rank ≤ d →
      PInv d M Md Pu Pv κ → ∀ v, 0 < v → v ≤ 1 → ∃ P : Vec m p → Vec m p, Continuous P ∧
        (∀ x, ‖P x‖ ≤ (5 * C * (1 + κ) ^ 5 * √v) * (1 + ‖x‖) ^ 5) ∧
        (∀ x, ‖errW t M v x - P x‖ ≤ (C * (1 + κ) ^ 5 * √v ^ 6) * (1 + ‖x‖) ^ 6) ∧
        ∀ x u y, ∃ q : Polynomial ℝ, q.natDegree ≤ 5 ∧ ∀ s : ℝ, ⟪y, P (x + s • u)⟫ = q.eval s := by
  obtain ⟨C, hC, h⟩ := truncation_jets_poly (m := m) (p := p) (d := d) 5 (by norm_num)
  refine ⟨C, hC, fun t ht M Md Pu Pv κ hM hP v hv hv1 => ?_⟩
  obtain ⟨J, h1, -, h3, -, -, h4, h5⟩ := h hP
  have hκ : 0 ≤ κ := (norm_nonneg _).trans hP.bd
  have hs0 : 0 ≤ √v := Real.sqrt_nonneg v
  have hs1 : √v ≤ 1 := Real.sqrt_le_one.2 hv1
  have hcM : Continuous fun x : Vec m p => toM x :=
    continuous_matrix fun i j => by simp only [toM_apply]; fun_prop
  have hcV : Continuous fun A : Matrix (Fin m) (Fin p) ℝ => ofM A :=
    (PiLp.continuous_toLp 2 _).comp (by fun_prop)
  have hfn : ∀ x : Vec m p, fn (√v • toM x) = √v * ‖x‖ := fun x => by
    rw [fn_smul, abs_of_nonneg hs0]; rfl
  refine ⟨fun x => ofM (∑ j ∈ Finset.Icc 1 5, J j (√v • toM x)), ?_, fun x => ?_, fun x => ?_,
    fun x u y => ?_⟩
  · exact hcV.comp (continuous_finsetSum _ fun j _ => (h1 j).comp (hcM.const_smul √v))
  · change fn (∑ j ∈ Finset.Icc 1 5, J j (√v • toM x)) ≤ _
    refine (fn_sum_le _ _).trans ?_
    have hx := norm_nonneg x
    have hb : ∀ j ∈ Finset.Icc 1 5, fn (J j (√v • toM x))
        ≤ C * (1 + κ) ^ 5 * √v * (1 + ‖x‖) ^ 5 := by
      intro j hj
      obtain ⟨j1, j5⟩ := Finset.mem_Icc.1 hj
      refine (h4 j j1 _).trans ?_
      rw [hfn, mul_pow]
      have a1 : κ ^ (j - 1) ≤ (1 + κ) ^ 5 :=
        (pow_le_pow_left₀ hκ (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith) (by omega))
      have a2 : √v ^ j ≤ √v := by
        calc √v ^ j ≤ √v ^ 1 := pow_le_pow_of_le_one hs0 hs1 j1
          _ = √v := pow_one _
      have a3 : ‖x‖ ^ j ≤ (1 + ‖x‖) ^ 5 :=
        (pow_le_pow_left₀ hx (by linarith) _).trans (pow_le_pow_right₀ (by linarith) j5)
      calc C * κ ^ (j - 1) * (√v ^ j * ‖x‖ ^ j)
          ≤ C * (1 + κ) ^ 5 * (√v * (1 + ‖x‖) ^ 5) :=
            mul_le_mul (mul_le_mul_of_nonneg_left a1 hC)
              (mul_le_mul a2 a3 (by positivity) hs0) (by positivity) (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
  · have hb := (ht (ofM M + √v • x))
    have htr : Trunc d M (toM (t (ofM M + √v • x))) (√v • toM x) :=
      IsBest.trunc (d := d) hM (M := M) (H := √v • toM x) (E := toM (t (ofM M + √v • x))) hb
    have h6 := h5 _ _ htr
    rw [hfn, mul_pow] at h6
    have hx := norm_nonneg x
    refine le_trans (le_of_eq ?_) (h6.trans ?_)
    · rfl
    have a1 : κ ^ 5 ≤ (1 + κ) ^ 5 := pow_le_pow_left₀ hκ (by linarith) _
    have a3 : ‖x‖ ^ (5 + 1) ≤ (1 + ‖x‖) ^ 6 := pow_le_pow_left₀ hx (by linarith) _
    calc C * κ ^ 5 * (√v ^ (5 + 1) * ‖x‖ ^ (5 + 1))
        ≤ C * (1 + κ) ^ 5 * (√v ^ 6 * (1 + ‖x‖) ^ 6) :=
          mul_le_mul (mul_le_mul_of_nonneg_left a1 hC)
            (mul_le_mul_of_nonneg_left a3 (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  · choose q hq hqe using fun (j : ℕ) (e : Fin m × Fin p) =>
      h3 j (√v • toM x) (√v • toM u) e.1 e.2
    refine ⟨∑ e, Polynomial.C (y e) * ∑ j ∈ Finset.Icc 1 5, q j e,
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ =>
        (Polynomial.natDegree_C_mul_le _ _).trans
          (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
            (hq j e).trans (Finset.mem_Icc.1 hj).2), fun s => ?_⟩
    have e1 : √v • toM (x + s • u) = √v • toM x + s • √v • toM u := by
      rw [toM_add, toM_smul, smul_add, smul_comm]
    rw [PiLp.inner_apply, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, ofM_apply, e1,
      Matrix.sum_apply]
    simp only [← hqe]
    simp [mul_comm]

/-! ### The loss along a line of targets -/

lemma norm_lr_one_le (R : Matrix (Fin p) (Fin p) ℝ) :
    ‖(lr (1 : Matrix (Fin m) (Fin m) ℝ) R : Vec m p →L[ℝ] Vec m p)‖ ≤ ‖R‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have h := fn_mul_right (toM x) R
  have e : lr (1 : Matrix (Fin m) (Fin m) ℝ) R x = ofM (toM x * R) := by
    have : toM (lr (1 : Matrix (Fin m) (Fin m) ℝ) R x) = toM x * R := by rw [toM_lr, Matrix.one_mul]
    exact congrArg ofM this
  rw [e, mul_comm]; exact h

/-- The loss at the target `T₀ + √v z X` is the loss along a line. -/
lemma meanLoss_line (t : Vec m p → Vec m p) (T₀ X : Matrix (Fin m) (Fin p) ℝ) (v z : ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) :
    meanLoss t (T₀ + (√v * z) • X) v Q
      = ell (errW t (T₀ * CFC.sqrt Q) v) (lr (1 : Matrix (Fin m) (Fin m) ℝ) (CFC.sqrt Q)⁻¹) √v
          (ofM (X * CFC.sqrt Q)) z := by
  unfold meanLoss ell
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  have e1 : ofM ((T₀ + (√v * z) • X) * CFC.sqrt Q)
      = ofM (T₀ * CFC.sqrt Q) + (√v * z) • ofM (X * CFC.sqrt Q) := by
    rw [Matrix.add_mul, Matrix.smul_mul]; rfl
  have e2 : ofM (T₀ * CFC.sqrt Q) + √v • (z • ofM (X * CFC.sqrt Q) + g)
      = ofM (T₀ * CFC.sqrt Q) + (√v * z) • ofM (X * CFC.sqrt Q) + √v • g := by module
  simp only [errW, e1, e2]
  rw [← map_smul, ← map_sub]
  congr 3
  abel

/-- The linear coefficient at the flat target. -/
noncomputable def linQ (t : Vec m p → Vec m p) (T₀ X : Matrix (Fin m) (Fin p) ℝ) (v : ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  linL (errW t (T₀ * CFC.sqrt Q) v) (lr (1 : Matrix (Fin m) (Fin m) ℝ) (CFC.sqrt Q)⁻¹) √v
    (ofM (X * CFC.sqrt Q))

/-- The factor that depends on the sample. -/
noncomputable def size (Q : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (1 + ‖Q⁻¹‖) ^ 24 + (1 + ‖Q‖) ^ 28

lemma pow_combine {X Y K F a b c : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ X) (hb0 : 0 ≤ b) (hb : b ≤ K * X) (hc0 : 0 ≤ c) (hc : c ≤ F * Y) :
    a ^ 2 * b ^ 10 * c ^ 14 ≤ (K ^ 10 * F ^ 14) * (X ^ 24 + Y ^ 28) := by
  have h1 : X ^ 12 * Y ^ 14 ≤ X ^ 24 + Y ^ 28 := by
    have h3 : 0 ≤ (X ^ 12 - Y ^ 14) ^ 2 := sq_nonneg _
    have h4 : 0 ≤ X ^ 12 * Y ^ 14 := by positivity
    have e : X ^ 24 + Y ^ 28 = (X ^ 12) ^ 2 + (Y ^ 14) ^ 2 := by ring
    rw [e]; nlinarith
  calc _ ≤ X ^ 2 * (K * X) ^ 10 * (F * Y) ^ 14 :=
        mul_le_mul (mul_le_mul (pow_le_pow_left₀ ha0 ha 2) (pow_le_pow_left₀ hb0 hb 10)
          (by positivity) (by positivity)) (pow_le_pow_left₀ hc0 hc 14) (by positivity)
          (by positivity)
    _ = (K ^ 10 * F ^ 14) * (X ^ 12 * Y ^ 14) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

lemma size_bound {Q S : Matrix (Fin p) (Fin p) ℝ} {V : Matrix (Fin p) (Fin d) ℝ} (h : Root Q S V)
    {k f y : ℝ} (hk : 0 ≤ k) (hf : 0 ≤ f) (hy0 : 0 ≤ y) (hy : y ≤ f * ‖S‖) :
    ‖S⁻¹‖ ^ 2 * (1 + k * ‖S⁻¹‖) ^ 10 * (1 + y) ^ 14
      ≤ ((1 + k) ^ 10 * (1 + f) ^ 14) * size Q := by
  have h1 := norm_root_inv_sq h
  have h2 : ‖S‖ ^ 2 = ‖Q‖ := by
    rw [← h.sq, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_eq_transpose_of_trivial, h.symm]
  have n1 := norm_nonneg S⁻¹
  have n2 := norm_nonneg S
  have b1 : ‖S⁻¹‖ ≤ 1 + ‖Q⁻¹‖ := by rw [← h1]; nlinarith
  have b2 : ‖S‖ ≤ 1 + ‖Q‖ := by rw [← h2]; nlinarith
  have m1 := norm_nonneg Q⁻¹
  have m2 := norm_nonneg Q
  have c1 : 1 + k * ‖S⁻¹‖ ≤ (1 + k) * (1 + ‖Q⁻¹‖) := by
    have := mul_le_mul_of_nonneg_left b1 hk
    nlinarith
  have c2 : 1 + y ≤ (1 + f) * (1 + ‖Q‖) := by
    have := mul_le_mul_of_nonneg_left b2 hf
    nlinarith
  exact pow_combine n1 b1
    (by positivity) c1 (by positivity) c2

lemma const_combine {C₀ C₁ r κ s y G Z : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hκ : 0 ≤ κ)
    (hs : 0 ≤ s) (hy : 0 ≤ y) (h : r ^ 2 * (1 + κ) ^ 10 * (1 + y) ^ 14 ≤ G * Z) :
    C₀ * (r ^ 2 * (C₁ * (1 + κ) ^ 5 * s ^ 6) * (5 * C₁ * (1 + κ) ^ 5 * s + s) * (1 + y) ^ 14)
      ≤ C₀ * (C₁ * (5 * C₁ + 1) * G) * s ^ 7 * Z := by
  have e1 : 5 * C₁ * (1 + κ) ^ 5 * s + s ≤ (5 * C₁ + 1) * (1 + κ) ^ 5 * s := by
    have : (1 : ℝ) ≤ (1 + κ) ^ 5 := one_le_pow₀ (by linarith)
    nlinarith
  calc _ ≤ C₀ * (r ^ 2 * (C₁ * (1 + κ) ^ 5 * s ^ 6) * ((5 * C₁ + 1) * (1 + κ) ^ 5 * s)
        * (1 + y) ^ 14) := by
        refine mul_le_mul_of_nonneg_left ?_ hC₀
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left e1 (by positivity)
    _ = C₀ * (C₁ * (5 * C₁ + 1)) * s ^ 7 * (r ^ 2 * (1 + κ) ^ 10 * (1 + y) ^ 14) := by ring
    _ ≤ C₀ * (C₁ * (5 * C₁ + 1)) * s ^ 7 * (G * Z) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- The pseudoinverse at the flat target. -/
lemma pInv_flat (hdm : d ≤ m) {Q : Matrix (Fin p) (Fin p) ℝ}
    (hr : Root Q (CFC.sqrt Q) (emb p d)) {μ₀ : ℝ} (hμ : 0 < μ₀) :
    ∃ Md Pu Pv, PInv d (flatT m p d μ₀ * CFC.sqrt Q) Md Pu Pv
      (μ₀⁻¹ * ‖(CFC.sqrt Q)⁻¹‖) := by
  have hD : Matrix.diagonal (fun _ : Fin d => μ₀) * Matrix.diagonal (fun _ : Fin d => μ₀⁻¹)
      = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext k; exact mul_inv_cancel₀ hμ.ne'
  have hDn : ‖(Matrix.diagonal (fun _ : Fin d => μ₀⁻¹) : Matrix (Fin d) (Fin d) ℝ)‖ ≤ μ₀⁻¹ := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    rw [Real.norm_of_nonneg (by positivity)]
  exact ⟨_, _, _, hr.pInv (emb_orth hdm) hD (Matrix.diagonal_transpose _) hDn le_rfl⟩

/-- **Interpolation of the loss for one sample Gram matrix.** -/
theorem meanLoss_interp (m p d : ℕ) (hdm : d ≤ m) (hdp : d ≤ p) :
    ∃ (w : ℕ → ℝ → ℝ) (C₀ : ℝ), 0 ≤ C₀ ∧
      (∀ i ∈ Finset.range 11, ∀ z, 0 ≤ z → z ≤ 1 → |w i z| ≤ C₀ * z ^ 2) ∧
      (∀ q : Polynomial ℝ, q.natDegree ≤ 10 → ∀ z, q.eval z = q.coeff 0 + q.coeff 1 * z
        + ∑ i ∈ Finset.range 11, q.eval (node 10 i) * w i z) ∧
      ∀ μ₀ > 0, ∀ B ≥ (0 : ℝ), ∃ C, 0 ≤ C ∧ ∀ (t : Vec m p → Vec m p),
        (∀ x, IsBest (lowRank d) x (t x)) → ∀ Q : Matrix (Fin p) (Fin p) ℝ, 0 ≤ Q → IsUnit Q.det →
        ∀ v, 0 < v → v ≤ 1 → ∀ u : Fin d → ℝ, (∀ i, |u i| ≤ 1) → ∀ z, 0 ≤ z → z ≤ 1 →
          |meanLoss t (flatT m p d μ₀ + (√v * z) • (B • dD m p u)) v Q
              - meanLoss t (flatT m p d μ₀ + (√v * 0) • (B • dD m p u)) v Q
              - linQ t (flatT m p d μ₀) (B • dD m p u) v Q * z
              - ∑ i ∈ Finset.range 11,
                  meanLoss t (flatT m p d μ₀ + (√v * node 10 i) • (B • dD m p u)) v Q * w i z|
            ≤ C * √v ^ 7 * size Q * z ^ 2 := by
  obtain ⟨w, C₀, hC₀, hw, hwp, hmain⟩ := ell_interp (Vec m p)
  obtain ⟨C₁, hC₁, hjet⟩ := errW_jets m p d
  refine ⟨w, C₀, hC₀, hw, hwp, fun μ₀ hμ B hB => ?_⟩
  set F := fn (emb m d) * fn (emb p d)ᵀ with hF
  have hF0 : 0 ≤ F := mul_nonneg (fn_nonneg _) (fn_nonneg _)
  refine ⟨C₀ * (C₁ * (5 * C₁ + 1) * ((1 + μ₀⁻¹) ^ 10 * (1 + B * F) ^ 14)), by positivity,
    fun t ht Q hQ hu v hv hv1 u hub z h0 h1 => ?_⟩
  have hr := root_sqrt (d := d) hQ hu hdp
  obtain ⟨Md, Pu, Pv, hP⟩ := pInv_flat hdm hr hμ
  set S := CFC.sqrt Q with hS
  set T₀ : Matrix (Fin m) (Fin p) ℝ := flatT m p d μ₀ with hT₀
  set κ := μ₀⁻¹ * ‖S⁻¹‖ with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hrank : (T₀ * S).rank ≤ d := by
    refine (Matrix.rank_mul_le_left _ _).trans ?_
    exact rank_flatT hμ.le
  obtain ⟨P, hPc, hPb, hWP, hline⟩ := hjet t ht _ _ _ _ _ hrank hP v hv hv1
  have hs0 : 0 ≤ √v := Real.sqrt_nonneg v
  have hs1 : √v ≤ 1 := Real.sqrt_le_one.2 hv1
  have hba : C₁ * (1 + κ) ^ 5 * √v ^ 6 ≤ 5 * C₁ * (1 + κ) ^ 5 * √v := by
    have h2 : √v ^ 6 ≤ √v := by
      calc √v ^ 6 ≤ √v ^ 1 := pow_le_pow_of_le_one hs0 hs1 (by norm_num)
        _ = √v := pow_one _
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C₁ * (1 + κ) ^ 5)
    have h4 : 0 ≤ C₁ * (1 + κ) ^ 5 * √v := by positivity
    linarith
  have key := hmain (errW t (T₀ * S) v) P (lr (1 : Matrix (Fin m) (Fin m) ℝ) S⁻¹) _ _ √v ‖S⁻¹‖
    (ofM (B • dD m p u * S)) (aesm_errW ht _ hv) hPc (by positivity) hba hs0 (norm_lr_one_le _)
    hPb hWP hline z h0 h1
  simp only [meanLoss_line, linQ, ← hS]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg z))
  -- the constant
  have hU : ‖ofM (B • dD m p u * S)‖ ≤ (B * F) * ‖S‖ := by
    change fn (B • dD m p u * S) ≤ _
    refine (fn_mul_right _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [fn_smul, abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_left (fn_dD_le hub) hB
  have hsize := size_bound hr (k := μ₀⁻¹) (f := B * F) (by positivity) (by positivity)
    (norm_nonneg _) hU
  rw [← hκ] at hsize
  exact const_combine hC₀ hC₁ hκ0 hs0 (norm_nonneg _) hsize

/-- `linQ` is linear in the direction. -/
lemma linQ_sum {t : Vec m p → Vec m p}
    (ht : ∀ x, IsBest (lowRank d) x (t x)) {μ₀ : ℝ} (hμ : 0 < μ₀) (B : ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) {v : ℝ} (hv : 0 < v)
    (u : Fin d → ℝ) :
    linQ t (flatT m p d μ₀) (B • dD m p u) v Q
      = ∑ i, u i * linQ t (flatT m p d μ₀) (B • dD m p (Pi.single i (1 : ℝ))) v Q := by
  have hrank : (flatT m p d μ₀ * CFC.sqrt Q).rank ≤ d := by
    refine (Matrix.rank_mul_le_left _ _).trans ?_
    exact rank_flatT hμ.le
  have hW : ∀ x : Vec m p, ‖errW t (flatT m p d μ₀ * CFC.sqrt Q) v x‖
      ≤ (2 * √v) * (1 + ‖x‖) ^ 1 := by
    intro x
    have h1 := (ht (ofM (flatT m p d μ₀ * CFC.sqrt Q) + √v • x)).2 _ (ofM_mem hrank)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg v)] at h1
    unfold errW
    set M := ofM (flatT m p d μ₀ * CFC.sqrt Q)
    have e : t (M + √v • x) - M = √v • x - (M + √v • x - t (M + √v • x)) := by abel
    rw [e]
    have h2 := norm_sub_le (√v • x) (M + √v • x - t (M + √v • x))
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg v)] at h2
    have := Real.sqrt_nonneg v
    nlinarith [norm_nonneg x]
  have e : ofM (B • dD m p u * CFC.sqrt Q)
      = ∑ i, u i • ofM (B • dD m p (Pi.single i (1 : ℝ)) * CFC.sqrt Q) := by
    have e1 : B • dD m p u * CFC.sqrt Q
        = ∑ i, u i • (B • dD m p (Pi.single i (1 : ℝ)) * CFC.sqrt Q) := by
      conv_lhs => rw [dD_sum u]
      rw [Finset.smul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_comm, Matrix.smul_mul]
    rw [e1]
    ext q
    simp [Matrix.sum_apply]
  unfold linQ
  rw [e]
  exact linL_sum (aesm_errW ht _ hv) hW _ _ _ _ _

end JepaIsotropy
