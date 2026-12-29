import JepaIsotropy.SoftBalancingStep

/-!
# Soft spectral balancing: the change of the risk for one sample Gram matrix

For an invertible `R` (later `R = Q_n^{1/2}`) the rescaled error is
`X = ([T R + √v G]_d - T R) R⁻¹ / √v`.  This file proves the three facts of Step 1 about it (a
bound, its limit `P_T(G)` as `v → 0` and `R → I`, and its mean `O(v)`), and then the change of the
loss under balancing, averaged over `G`.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder

variable {m p d : ℕ}

/-! ### Measurability of a truncation -/

lemma ae_differentiable_affine (K : Set (Vec m p)) (a : Vec m p) {s : ℝ} (hs : s ≠ 0) :
    ∀ᵐ g ∂(stdGaussian (Vec m p)), DifferentiableAt ℝ (pot K) (a + s • g) := by
  have h1 : ∀ᵐ x ∂(volume : Measure (Vec m p)), DifferentiableAt ℝ (pot K) x := by
    filter_upwards [(Metric.lipschitz_infDist_pt K).ae_differentiableAt (μ := volume)] with x hx
    unfold pot
    have h1 : DifferentiableAt ℝ (fun y : Vec m p => ‖y‖ ^ 2) x := differentiableAt_id.norm_sq ℝ
    have h2 : DifferentiableAt ℝ (fun y : Vec m p => Metric.infDist y K ^ 2) x := hx.pow 2
    have h3 : DifferentiableAt ℝ (fun y : Vec m p => ‖y‖ ^ 2 - Metric.infDist y K ^ 2) x :=
      h1.sub h2
    simpa only [div_eq_mul_inv] using h3.mul_const (2 : ℝ)⁻¹
  suffices h2 : ∀ᵐ g ∂(volume : Measure (Vec m p)), DifferentiableAt ℝ (pot K) (a + s • g) from
    stdGaussian_absolutelyContinuous.ae_le h2
  rw [ae_iff] at h1 ⊢
  set N := {x : Vec m p | ¬ DifferentiableAt ℝ (pot K) x} with hN
  have e : {g : Vec m p | ¬ DifferentiableAt ℝ (pot K) (a + s • g)}
      = (fun g => s • g) ⁻¹' ((fun x => a + x) ⁻¹' N) := rfl
  rw [e, Measure.addHaar_preimage_smul _ hs, measure_preimage_add, h1, mul_zero]

lemma aesm_trunc {r : ℕ} {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank r) x (t x))
    (a : Vec m p) {s : ℝ} (hs : s ≠ 0) :
    AEStronglyMeasurable (fun g => t (a + s • g)) (stdGaussian (Vec m p)) := by
  have h1 : Measurable fun g : Vec m p => grad (lowRank r) (a + s • g) :=
    (measurable_grad _).comp (by fun_prop)
  refine h1.aestronglyMeasurable.congr ?_
  filter_upwards [ae_differentiable_affine (lowRank r) a hs] with g hg
  exact (ht _).grad_eq hg

lemma integrable_one_add_norm_pow (k : ℕ) :
    Integrable (fun g : Vec m p => (1 + ‖g‖) ^ k) (stdGaussian (Vec m p)) := by
  have h : ∀ j : ℕ, Integrable (fun g : Vec m p => ‖g‖ ^ j) (stdGaussian (Vec m p)) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    exact (IsGaussian.memLp_id (stdGaussian (Vec m p)) j (by simp)).integrable_norm_pow hj.ne'
  simp only [add_pow, one_pow, one_mul]
  exact integrable_finsetSum _ fun j _ => (h _).mul_const _

/-! ### The rescaled error -/

/-- `X = ([T R + √v G]_d - T R) R⁻¹ / √v`. -/
noncomputable def errX (t : Vec m p → Vec m p) (T : Matrix (Fin m) (Fin p) ℝ) (v : ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (g : Vec m p) : Vec m p :=
  lr (1 : Matrix (Fin m) (Fin m) ℝ) R⁻¹ ((√v)⁻¹ • (t (ofM (T * R) + √v • g) - ofM (T * R)))

lemma norm_lr_right_le (R : Matrix (Fin p) (Fin p) ℝ) (x : Vec m p) :
    ‖lr (1 : Matrix (Fin m) (Fin m) ℝ) R x‖ ≤ ‖x‖ * ‖R‖ := by
  have h : lr (1 : Matrix (Fin m) (Fin m) ℝ) R x = ofM (toM x * R) := by
    rw [lr_apply, Matrix.one_mul]
  rw [h]; exact fn_mul_right (toM x) R

section fixed

variable {t : Vec m p → Vec m p} {T : Matrix (Fin m) (Fin p) ℝ}

lemma aesm_errX (ht : ∀ x, IsBest (lowRank d) x (t x)) {v : ℝ} (hv : 0 < v)
    (R : Matrix (Fin p) (Fin p) ℝ) :
    AEStronglyMeasurable (errX t T v R) (stdGaussian (Vec m p)) := by
  have h1 := aesm_trunc ht (ofM (T * R)) (Real.sqrt_pos.2 hv).ne'
  exact (lr (1 : Matrix (Fin m) (Fin m) ℝ) R⁻¹).continuous.comp_aestronglyMeasurable
    ((h1.sub aestronglyMeasurable_const).const_smul (√v)⁻¹)

/-- The structure `Trunc` for the noise `√v G`. -/
lemma trunc_noise (ht : ∀ x, IsBest (lowRank d) x (t x)) {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : M.rank ≤ d) (s : ℝ) (g : Vec m p) :
    Trunc d M (toM (t (ofM M + s • g))) (s • toM g) :=
  IsBest.trunc hM (ht (ofM M + s • g))

lemma norm_errX_le (ht : ∀ x, IsBest (lowRank d) x (t x)) (hT : T.rank ≤ d) {v : ℝ} (hv : 0 < v)
    (R : Matrix (Fin p) (Fin p) ℝ) (g : Vec m p) : ‖errX t T v R g‖ ≤ 2 * ‖R⁻¹‖ * ‖g‖ := by
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have h1 := (trunc_noise ht ((Matrix.rank_mul_le_left T R).trans hT) (√v) g).err_le
  rw [bal_fn_smul, abs_of_pos hs] at h1
  have h2 : ‖t (ofM (T * R) + √v • g) - ofM (T * R)‖ ≤ 2 * (√v * ‖g‖) := h1
  refine (norm_lr_right_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (√v)⁻¹ * ‖t (ofM (T * R) + √v • g) - ofM (T * R)‖ * ‖R⁻¹‖
      ≤ (√v)⁻¹ * (2 * (√v * ‖g‖)) * ‖R⁻¹‖ := by gcongr
    _ = _ := by field_simp

/-- `T R` has rank `d` and `1 / σ_d(T R) ≤ ‖R⁻¹‖ / σ_d(T)`. -/
lemma exists_pInv_mul (hd : 0 < d) (hT : T.rank = d) {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : IsUnit R.det) : ∃ Md Pu Pv, PInv d (T * R) Md Pu Pv ((sing T (d - 1))⁻¹ * ‖R⁻¹‖) := by
  have hs := (exists_pInv hd hT).1
  have hM : (T * R).rank = d := by rw [Matrix.rank_mul_eq_left_of_isUnit_det R T hR, hT]
  obtain ⟨hs', Md, Pu, Pv, h⟩ := exists_pInv hd hM
  refine ⟨Md, Pu, Pv, { h with bd := h.bd.trans ?_ }⟩
  have h1 := sing_mul_le (T * R) R⁻¹ (d - 1)
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR, Matrix.mul_one] at h1
  rw [inv_mul_eq_div, le_div_iff₀ hs, inv_mul_le_iff₀ hs']
  exact h1

/-! ### The limit of the error -/

section proj

variable {M : Matrix (Fin m) (Fin p) ℝ} {Td Md : Matrix (Fin p) (Fin m) ℝ}
  {Pu₀ Pu : Matrix (Fin m) (Fin m) ℝ} {Pv₀ Pv : Matrix (Fin p) (Fin p) ℝ} {κ₀ κ : ℝ}

lemma norm_triple_le {a b c e : ℕ} {A : Matrix (Fin a) (Fin b) ℝ} {B : Matrix (Fin b) (Fin c) ℝ}
    {C : Matrix (Fin c) (Fin e) ℝ} {x y z : ℝ} (hA : ‖A‖ ≤ x) (hB : ‖B‖ ≤ y) (hC : ‖C‖ ≤ z) :
    ‖A * B * C‖ ≤ x * y * z := by
  have hx := (norm_nonneg A).trans hA
  have hy := (norm_nonneg B).trans hB
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ hC (norm_nonneg _) (by positivity))
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hA hB (norm_nonneg _) hx)

/-- The projections of two nearby matrices of rank `d` are close. -/
lemma proj_close (h₀ : PInv d T Td Pu₀ Pv₀ κ₀) (h : PInv d M Md Pu Pv κ) :
    ‖Pu - Pu₀‖ ≤ (κ + κ₀) * ‖M - T‖ ∧ ‖Pv - Pv₀‖ ≤ (κ + κ₀) * ‖M - T‖ := by
  have hTM : ‖T - M‖ = ‖M - T‖ := norm_sub_rev _ _
  constructor
  · have a1 : (1 - Pu₀) * Pu = (1 - Pu₀) * (M - T) * Md := by
      rw [Matrix.mul_sub, h₀.perp_mul, sub_zero, Matrix.mul_assoc, h.hu]
    have a2 : (1 - Pu) * Pu₀ = (1 - Pu) * (T - M) * Td := by
      rw [Matrix.mul_sub, h.perp_mul, sub_zero, Matrix.mul_assoc, h₀.hu]
    have a3 : Pu - Pu₀ = (1 - Pu₀) * Pu - ((1 - Pu) * Pu₀)ᵀ := by
      rw [Matrix.transpose_mul, h.pu.compl.symm, h₀.pu.symm, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one]; abel
    have b1 := norm_triple_le h₀.pu.compl.norm_le_one (le_refl ‖M - T‖) h.bd
    have b2 := norm_triple_le h.pu.compl.norm_le_one hTM.le h₀.bd
    rw [a3]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_transpose, a1, a2]; linarith
  · have a1 : Pv * (1 - Pv₀) = Md * (M - T) * (1 - Pv₀) := by
      rw [Matrix.mul_assoc, Matrix.sub_mul, h₀.mul_perp, sub_zero, ← Matrix.mul_assoc, h.hv]
    have a2 : Pv₀ * (1 - Pv) = Td * (T - M) * (1 - Pv) := by
      rw [Matrix.mul_assoc, Matrix.sub_mul, h.mul_perp, sub_zero, ← Matrix.mul_assoc, h₀.hv]
    have a3 : Pv - Pv₀ = Pv * (1 - Pv₀) - (Pv₀ * (1 - Pv))ᵀ := by
      rw [Matrix.transpose_mul, h.pv.compl.symm, h₀.pv.symm, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one]; abel
    have b1 := norm_triple_le h.bd (le_refl ‖M - T‖) h₀.pv.compl.norm_le_one
    have b2 := norm_triple_le h₀.bd hTM.le h.pv.compl.norm_le_one
    rw [a3]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_transpose, a1, a2]; linarith

lemma tang_close (h₀ : PInv d T Td Pu₀ Pv₀ κ₀) (h : PInv d M Md Pu Pv κ)
    (H : Matrix (Fin m) (Fin p) ℝ) :
    fn (tang Pu Pv H - tang Pu₀ Pv₀ H) ≤ 2 * ((κ + κ₀) * ‖M - T‖) * fn H := by
  obtain ⟨h1, h2⟩ := proj_close h₀ h
  have hη := fn_nonneg H
  have e : tang Pu Pv H - tang Pu₀ Pv₀ H
      = (Pu - Pu₀) * H * (1 - Pv) + (1 - Pu₀) * H * (Pv - Pv₀) := by
    simp only [tang, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul]
    abel
  rw [e]
  have h0 : 0 ≤ (κ + κ₀) * ‖M - T‖ := (norm_nonneg _).trans h1
  have b1 : fn ((Pu - Pu₀) * H * (1 - Pv)) ≤ ((κ + κ₀) * ‖M - T‖) * fn H := by
    calc _ ≤ fn ((Pu - Pu₀) * H) * ‖1 - Pv‖ := fn_mul_right _ _
      _ ≤ fn ((Pu - Pu₀) * H) :=
          mul_le_of_le_one_right (fn_nonneg _) h.pv.compl.norm_le_one
      _ ≤ _ := (fn_mul_left _ _).trans (mul_le_mul_of_nonneg_right h1 hη)
  have b2 : fn ((1 - Pu₀) * H * (Pv - Pv₀)) ≤ ((κ + κ₀) * ‖M - T‖) * fn H := by
    calc _ ≤ fn ((1 - Pu₀) * H) * ‖Pv - Pv₀‖ := fn_mul_right _ _
      _ ≤ fn H * ((κ + κ₀) * ‖M - T‖) := by
          refine mul_le_mul ?_ h2 (norm_nonneg _) hη
          exact (fn_mul_left _ _).trans (mul_le_of_le_one_left hη h₀.pu.compl.norm_le_one)
      _ = _ := mul_comm _ _
  refine (fn_add_le _ _).trans ?_
  linarith

end proj

/-- The error before unwhitening is close to `P_T(G)`. -/
lemma preErr_close (hd : 0 < d) (hT : T.rank = d) (ht : ∀ x, IsBest (lowRank d) x (t x))
    {Td : Matrix (Fin p) (Fin m) ℝ} {Pu : Matrix (Fin m) (Fin m) ℝ} {Pv : Matrix (Fin p) (Fin p) ℝ}
    (h₀ : PInv d T Td Pu Pv (sing T (d - 1))⁻¹) {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : IsUnit R.det) (hR2 : ‖R⁻¹‖ ≤ 2) {v : ℝ} (hv : 0 < v) (g : Vec m p) :
    ‖(√v)⁻¹ • (t (ofM (T * R) + √v • g) - ofM (T * R)) - tangL Pu Pv g‖
      ≤ 28 * (sing T (d - 1))⁻¹ * ‖g‖ ^ 2 * √v
        + 6 * (sing T (d - 1))⁻¹ * ‖T‖ * ‖g‖ * ‖R - 1‖ := by
  have hsT := (exists_pInv hd hT).1
  obtain ⟨Md, Pu', Pv', h⟩ := exists_pInv_mul hd hT hR
  set κ₀ := (sing T (d - 1))⁻¹ with hκ₀
  have hκ0 : 0 < κ₀ := inv_pos.2 hsT
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have hκ : κ₀ * ‖R⁻¹‖ ≤ 2 * κ₀ := by nlinarith
  have hg : 0 ≤ ‖g‖ := norm_nonneg g
  have h1 := h.first_order (trunc_noise ht ((Matrix.rank_mul_le_left T R).trans hT.le) (√v) g)
  have h2 := tang_close h₀ h (toM g)
  have h3 : ‖T * R - T‖ ≤ ‖T‖ * ‖R - 1‖ := by
    have : T * R - T = T * (R - 1) := by rw [Matrix.mul_sub, Matrix.mul_one]
    rw [this]; exact Matrix.l2_opNorm_mul _ _
  rw [bal_fn_smul, abs_of_pos hs] at h1
  set F := toM (t (ofM (T * R) + √v • g)) - T * R with hF
  have e1 : (√v)⁻¹ • (t (ofM (T * R) + √v • g) - ofM (T * R)) - tangL Pu Pv g
      = ofM ((√v)⁻¹ • (F - tang Pu' Pv' (√v • toM g))
          + (tang Pu' Pv' (toM g) - tang Pu Pv (toM g))) := by
    rw [tangL_apply]
    have h4 : tang Pu' Pv' (√v • toM g) = √v • tang Pu' Pv' (toM g) := by
      simp only [tang, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]
    have h5 : (√v)⁻¹ • F - tang Pu Pv (toM g) = (√v)⁻¹ • (F - tang Pu' Pv' (√v • toM g))
        + (tang Pu' Pv' (toM g) - tang Pu Pv (toM g)) := by
      have h6 : (√v)⁻¹ • (√v • tang Pu' Pv' (toM g)) = tang Pu' Pv' (toM g) := by
        rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      rw [h4, smul_sub (√v)⁻¹ F, h6]; abel
    exact congrArg ofM h5
  rw [e1]
  refine (fn_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [bal_fn_smul, abs_of_pos (inv_pos.2 hs)]
    calc (√v)⁻¹ * fn (F - tang Pu' Pv' (√v • toM g))
        ≤ (√v)⁻¹ * (14 * (κ₀ * ‖R⁻¹‖) * (√v * fn (toM g)) ^ 2) := by gcongr
      _ = 14 * (κ₀ * ‖R⁻¹‖) * fn (toM g) ^ 2 * √v := by field_simp
      _ ≤ 14 * (2 * κ₀) * fn (toM g) ^ 2 * √v := by gcongr
      _ = _ := by change _ = 28 * κ₀ * fn (toM g) ^ 2 * √v; ring
  · refine h2.trans ?_
    change _ ≤ 6 * κ₀ * ‖T‖ * fn (toM g) * ‖R - 1‖
    have hg' := fn_nonneg (toM g)
    have hT' := norm_nonneg T
    have hR' := norm_nonneg (R - 1)
    have h6 : (κ₀ * ‖R⁻¹‖ + κ₀) * ‖T * R - T‖ ≤ (3 * κ₀) * (‖T‖ * ‖R - 1‖) :=
      mul_le_mul (by linarith) h3 (norm_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h6 hg']

/-- The filter `v → 0⁺`, `R → I`. -/
def limF (p : ℕ) : Filter (ℝ × Matrix (Fin p) (Fin p) ℝ) := 𝓝[>] 0 ×ˢ 𝓝 1

lemma limF_fst : Tendsto Prod.fst (limF p) (𝓝[>] 0) := tendsto_fst
lemma limF_snd : Tendsto Prod.snd (limF p) (𝓝 1) := tendsto_snd

lemma limF_eventually : ∀ᶠ q : ℝ × Matrix (Fin p) (Fin p) ℝ in limF p,
    0 < q.1 ∧ q.1 ≤ 1 ∧ IsUnit q.2.det ∧ ‖q.2⁻¹‖ ≤ 2 := by
  have h1 : ∀ᶠ q : ℝ × Matrix (Fin p) (Fin p) ℝ in limF p, 0 < q.1 :=
    limF_fst.eventually self_mem_nhdsWithin
  have h2 : ∀ᶠ q : ℝ × Matrix (Fin p) (Fin p) ℝ in limF p, q.1 ≤ 1 :=
    (limF_fst.mono_right nhdsWithin_le_nhds).eventually_le_const zero_lt_one
  have h3 : ∀ᶠ q : ℝ × Matrix (Fin p) (Fin p) ℝ in limF p, ‖q.2 - 1‖ < 1 / 2 := by
    have : Tendsto (fun q : ℝ × Matrix (Fin p) (Fin p) ℝ => ‖q.2 - 1‖) (limF p) (𝓝 0) := by
      simpa using ((limF_snd (p := p)).sub_const 1).norm
    exact this.eventually_lt_const (by norm_num)
  filter_upwards [h1, h2, h3] with q a1 a2 a3
  obtain ⟨b1, b2⟩ := norm_inv_sub_one_le a3.le
  refine ⟨a1, a2, b1, ?_⟩
  have b3 := norm_add_le (q.2⁻¹ - 1) (1 : Matrix (Fin p) (Fin p) ℝ)
  rw [sub_add_cancel] at b3
  have := norm_one_le p
  linarith

/-- **(eq:bal_limit)**, for a fixed `G`: `X → P_T(G)`. -/
lemma errX_tendsto (hd : 0 < d) (hT : T.rank = d) (ht : ∀ x, IsBest (lowRank d) x (t x))
    {Td : Matrix (Fin p) (Fin m) ℝ} {Pu : Matrix (Fin m) (Fin m) ℝ} {Pv : Matrix (Fin p) (Fin p) ℝ}
    (h₀ : PInv d T Td Pu Pv (sing T (d - 1))⁻¹) (g : Vec m p) :
    Tendsto (fun q => errX t T q.1 q.2 g) (limF p) (𝓝 (tangL Pu Pv g)) := by
  have hv : Tendsto (fun q : ℝ × Matrix (Fin p) (Fin p) ℝ => √q.1) (limF p) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp ((limF_fst (p := p)).mono_right nhdsWithin_le_nhds)
    rwa [Real.sqrt_zero] at this
  have hR : Tendsto (fun q : ℝ × Matrix (Fin p) (Fin p) ℝ => ‖q.2 - 1‖) (limF p) (𝓝 0) := by
    simpa using ((limF_snd (p := p)).sub_const 1).norm
  have hpre : Tendsto (fun q : ℝ × Matrix (Fin p) (Fin p) ℝ =>
      (√q.1)⁻¹ • (t (ofM (T * q.2) + √q.1 • g) - ofM (T * q.2))) (limF p)
      (𝓝 (tangL Pu Pv g)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb := (hv.const_mul (28 * (sing T (d - 1))⁻¹ * ‖g‖ ^ 2)).add
      (hR.const_mul (6 * (sing T (d - 1))⁻¹ * ‖T‖ * ‖g‖))
    rw [mul_zero, mul_zero, add_zero] at hb
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [limF_eventually (p := p)] with q hq
    exact preErr_close hd hT ht h₀ hq.2.2.1 hq.2.2.2 hq.1 g
  have hinv : Tendsto (fun q : ℝ × Matrix (Fin p) (Fin p) ℝ => q.2⁻¹) (limF p) (𝓝 1) := by
    have h1 : ContinuousAt (fun A : Matrix (Fin p) (Fin p) ℝ => A⁻¹) 1 :=
      continuousAt_inv continuousAt_id (by simp)
    have h2 := h1.tendsto.comp (limF_snd (p := p))
    rwa [inv_one] at h2
  have h1 := (bal_continuous_toM.tendsto _).comp hpre
  have h2 : Continuous fun q : Matrix (Fin m) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ => ofM (q.1 * q.2) :=
    bal_continuous_ofM.comp (continuous_fst.matrix_mul continuous_snd)
  have h3 := (h2.tendsto (toM (tangL Pu Pv g), 1)).comp (h1.prodMk_nhds hinv)
  simp only [Matrix.mul_one, ofM_toM] at h3
  refine h3.congr fun q => ?_
  rw [errX, lr_apply, Matrix.one_mul]; rfl

/-! ### The mean of the error -/

/-- `E Q_M(G) = 0`. -/
lemma PInv.bal_integral_quad {M : Matrix (Fin m) (Fin p) ℝ} {Md : Matrix (Fin p) (Fin m) ℝ}
    {Pu : Matrix (Fin m) (Fin m) ℝ} {Pv : Matrix (Fin p) (Fin p) ℝ} {κ : ℝ}
    (h : PInv d M Md Pu Pv κ) (β : Vec m p) :
    Integrable (fun g : Vec m p => ⟪ofM (quad Md Pu Pv (toM g)), β⟫) (stdGaussian (Vec m p)) ∧
      ∫ g : Vec m p, ⟪ofM (quad Md Pu Pv (toM g)), β⟫ ∂(stdGaussian (Vec m p)) = 0 := by
  set b := toM β with hb
  have h1 := integral_quadForm (lr (1 - Pu) (Md * b * (1 - Pv)) : Vec m p →L[ℝ] Vec m p)
  have h2 := integral_quadForm (lr ((1 - Pu) * b * Md) (1 - Pv) : Vec m p →L[ℝ] Vec m p)
  have h3 := integral_quadForm (bal_tw Mdᵀ ((1 - Pu) * b * (1 - Pv)) : Vec m p →L[ℝ] Vec m p)
  have hv := h.perp_md
  have hu := h.md_perp
  have z1 : tr (lr (1 - Pu) (Md * b * (1 - Pv)) : Vec m p →L[ℝ] Vec m p) = 0 := by
    rw [tr_lr, Matrix.trace_mul_comm (Md * b), ← Matrix.mul_assoc, hv, Matrix.zero_mul,
      Matrix.trace_zero, mul_zero]
  have z2 : tr (lr ((1 - Pu) * b * Md) (1 - Pv) : Vec m p →L[ℝ] Vec m p) = 0 := by
    rw [tr_lr, Matrix.trace_mul_comm ((1 - Pu) * b), ← Matrix.mul_assoc, hu, Matrix.zero_mul,
      Matrix.trace_zero, zero_mul]
  have z3 : tr (bal_tw Mdᵀ ((1 - Pu) * b * (1 - Pv)) : Vec m p →L[ℝ] Vec m p) = 0 := by
    rw [tr_tw, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Md, hu,
      Matrix.zero_mul, Matrix.trace_zero]
  rw [z1] at h1; rw [z2] at h2; rw [z3] at h3
  have e : ∀ g : Vec m p, ⟪ofM (quad Md Pu Pv (toM g)), β⟫
      = ⟪g, lr (1 - Pu) (Md * b * (1 - Pv)) g⟫ + ⟪g, lr ((1 - Pu) * b * Md) (1 - Pv) g⟫
        + ⟪g, bal_tw Mdᵀ ((1 - Pu) * b * (1 - Pv)) g⟫ := by
    intro g
    simp only [inner_eq, lr_apply, tw_apply, toM_ofM, quad, normal, ← hb]
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, h.pu.compl.symm, h.pv.compl.symm]
    set G := toM g
    congr 1
    · congr 1
      · -- `Q' Gᵀ P' G Md b`
        calc ((1 - Pv) * (Gᵀ * (1 - Pu)) * (G * Md) * b).trace
            = ((1 - Pv) * (Gᵀ * (1 - Pu) * G * Md * b)).trace := by simp only [Matrix.mul_assoc]
          _ = (Gᵀ * (1 - Pu) * G * Md * b * (1 - Pv)).trace := Matrix.trace_mul_comm _ _
          _ = _ := by simp only [Matrix.mul_assoc]
      · calc (Md * (G * ((1 - Pv) * (Gᵀ * (1 - Pu)))) * b).trace
            = ((Md * G * (1 - Pv)) * (Gᵀ * (1 - Pu) * b)).trace := by simp only [Matrix.mul_assoc]
          _ = ((Gᵀ * (1 - Pu) * b) * (Md * G * (1 - Pv))).trace := Matrix.trace_mul_comm _ _
          _ = _ := by simp only [Matrix.mul_assoc]
    · calc ((1 - Pv) * (Gᵀ * (Mdᵀ * Gᵀ) * (1 - Pu)) * b).trace
          = ((1 - Pv) * (Gᵀ * Mdᵀ * Gᵀ * (1 - Pu) * b)).trace := by simp only [Matrix.mul_assoc]
        _ = (Gᵀ * Mdᵀ * Gᵀ * (1 - Pu) * b * (1 - Pv)).trace := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
  simp only [e]
  have i12 : Integrable (fun g : Vec m p => ⟪g, lr (1 - Pu) (Md * b * (1 - Pv)) g⟫
      + ⟪g, lr ((1 - Pu) * b * Md) (1 - Pv) g⟫) (stdGaussian (Vec m p)) := h1.1.add h2.1
  refine ⟨i12.add h3.1, ?_⟩
  rw [integral_add i12 h3.1, integral_add h1.1 h2.1, h1.2, h2.2, h3.2]
  norm_num

/-- `E P_M(G) = 0`. -/
lemma PInv.integral_tangL {M : Matrix (Fin m) (Fin p) ℝ} {Md : Matrix (Fin p) (Fin m) ℝ}
    {Pu : Matrix (Fin m) (Fin m) ℝ} {Pv : Matrix (Fin p) (Fin p) ℝ} {κ : ℝ}
    (h : PInv d M Md Pu Pv κ) (β : Vec m p) :
    Integrable (fun g : Vec m p => ⟪tangL Pu Pv g, β⟫) (stdGaussian (Vec m p)) ∧
      ∫ g : Vec m p, ⟪tangL Pu Pv g, β⟫ ∂(stdGaussian (Vec m p)) = 0 := by
  have e : ∀ g : Vec m p, ⟪tangL Pu Pv g, β⟫ = ⟪tangL Pu Pv β, g⟫ := fun g => by
    rw [h.adjoint_tangL, real_inner_comm]
  simp only [e]
  exact ⟨(memLp_inner _).integrable one_le_two,
    integral_strongDual_stdGaussian (innerSL ℝ (tangL Pu Pv β))⟩

/-- **(eq:bal_mean).**  `|E ⟨X, a⟩| ≤ C v ‖R⁻¹‖³`. -/
lemma errX_mean (hd : 0 < d) (hT : T.rank = d) (ht : ∀ x, IsBest (lowRank d) x (t x))
    (a : Vec m p) : ∃ C ≥ 0, ∀ v : ℝ, 0 < v → ∀ R : Matrix (Fin p) (Fin p) ℝ, IsUnit R.det →
      Integrable (fun g => ⟪errX t T v R g, a⟫) (stdGaussian (Vec m p)) ∧
      |∫ g, ⟪errX t T v R g, a⟫ ∂(stdGaussian (Vec m p))| ≤ C * v * ‖R⁻¹‖ ^ 3 := by
  set κ₀ := (sing T (d - 1))⁻¹ with hκ₀
  set I := ∫ g : Vec m p, (1 + ‖g‖) ^ 3 ∂(stdGaussian (Vec m p)) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun g => by positivity
  refine ⟨160 * κ₀ ^ 2 * ‖a‖ * I, by positivity, fun v hv R hR => ?_⟩
  obtain ⟨Md, Pu, Pv, h⟩ := exists_pInv_mul hd hT hR
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have hss : √v * √v = v := Real.mul_self_sqrt hv.le
  set β : Vec m p := lr (1 : Matrix (Fin m) (Fin m) ℝ) (R⁻¹)ᵀ a with hβ
  have hβn : ‖β‖ ≤ ‖a‖ * ‖R⁻¹‖ := by
    have := norm_lr_right_le (R⁻¹)ᵀ a
    rwa [norm_transpose] at this
  have hadj : ∀ x : Vec m p, ⟪lr (1 : Matrix (Fin m) (Fin m) ℝ) R⁻¹ x, a⟫ = ⟪x, β⟫ := by
    intro x
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_lr, Matrix.transpose_one]
  have iX : Integrable (fun g => ⟪errX t T v R g, a⟫) (stdGaussian (Vec m p)) := by
    refine ((integrable_one_add_norm_pow (m := m) (p := p) 1).const_mul (2 * ‖R⁻¹‖ * ‖a‖)).mono'
      ((aesm_errX ht hv R).inner aestronglyMeasurable_const) (Eventually.of_forall fun g => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    have h1 := norm_errX_le ht hT.le hv R g
    calc ‖errX t T v R g‖ * ‖a‖ ≤ (2 * ‖R⁻¹‖ * ‖g‖) * ‖a‖ := by gcongr
      _ = 2 * ‖R⁻¹‖ * ‖a‖ * ‖g‖ := by ring
      _ ≤ _ := by gcongr; linarith
  refine ⟨iX, ?_⟩
  -- the linear and the quadratic term
  obtain ⟨iL, hL0⟩ := h.integral_tangL β
  obtain ⟨iq, hq0⟩ := h.bal_integral_quad β
  have iS : Integrable (fun g : Vec m p => ⟪tangL Pu Pv g, β⟫
      + √v * ⟪ofM (quad Md Pu Pv (toM g)), β⟫) (stdGaussian (Vec m p)) := iL.add (iq.const_mul _)
  have hS0 : ∫ g : Vec m p, (⟪tangL Pu Pv g, β⟫ + √v * ⟪ofM (quad Md Pu Pv (toM g)), β⟫)
      ∂(stdGaussian (Vec m p)) = 0 := by
    rw [integral_add iL (iq.const_mul _), integral_const_mul, hL0, hq0]; norm_num
  have hpt : ∀ g : Vec m p, |⟪errX t T v R g, a⟫
      - (⟪tangL Pu Pv g, β⟫ + √v * ⟪ofM (quad Md Pu Pv (toM g)), β⟫)|
      ≤ 160 * κ₀ ^ 2 * ‖a‖ * v * ‖R⁻¹‖ ^ 3 * (1 + ‖g‖) ^ 3 := by
    intro g
    have h1 := h.second_order (trunc_noise ht ((Matrix.rank_mul_le_left T R).trans hT.le) (√v) g)
    rw [bal_fn_smul, abs_of_pos hs] at h1
    set F := toM (t (ofM (T * R) + √v • g)) - T * R with hF
    have h4 : tang Pu Pv (√v • toM g) = √v • tang Pu Pv (toM g) := by
      simp only [tang, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]
    have h5 : quad Md Pu Pv (√v • toM g) = v • quad Md Pu Pv (toM g) := by
      simp only [quad, normal, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        smul_add, hss]
    rw [h4, h5] at h1
    have e : ⟪errX t T v R g, a⟫
        - (⟪tangL Pu Pv g, β⟫ + √v * ⟪ofM (quad Md Pu Pv (toM g)), β⟫)
        = (√v)⁻¹ * ⟪ofM (F - √v • tang Pu Pv (toM g) - v • quad Md Pu Pv (toM g)), β⟫ := by
      have e1 : ofM (F - √v • tang Pu Pv (toM g) - v • quad Md Pu Pv (toM g))
          = (t (ofM (T * R) + √v • g) - ofM (T * R)) - √v • tangL Pu Pv g
            - v • ofM (quad Md Pu Pv (toM g)) := by rw [tangL_apply]; rfl
      rw [e1, errX, hadj, inner_smul_left, inner_sub_left (_ - _), inner_sub_left _ (√v • _),
        inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      have : (√v)⁻¹ * v = √v := by
        nth_rewrite 2 [← hss]; rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
      rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hs.ne', this]; ring
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hs)]
    have h6 : fn (toM g) ≤ 1 + ‖g‖ := by change ‖g‖ ≤ _; linarith
    calc (√v)⁻¹ * |⟪ofM (F - √v • tang Pu Pv (toM g) - v • quad Md Pu Pv (toM g)), β⟫|
        ≤ (√v)⁻¹ * ((160 * (κ₀ * ‖R⁻¹‖) ^ 2 * (√v * fn (toM g)) ^ 3) * (‖a‖ * ‖R⁻¹‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul h1 hβn (norm_nonneg _) (by have := fn_nonneg (toM g); positivity))
      _ = 160 * κ₀ ^ 2 * ‖a‖ * (√v * √v) * ‖R⁻¹‖ ^ 3 * fn (toM g) ^ 3 := by field_simp
      _ ≤ _ := by rw [hss]; gcongr; exact fn_nonneg _
  have e : ∫ g, ⟪errX t T v R g, a⟫ ∂(stdGaussian (Vec m p))
      = ∫ g, (⟪errX t T v R g, a⟫ - (⟪tangL Pu Pv g, β⟫
        + √v * ⟪ofM (quad Md Pu Pv (toM g)), β⟫)) ∂(stdGaussian (Vec m p)) := by
    rw [integral_sub iX iS, hS0, sub_zero]
  rw [e]
  refine (abs_integral_le_integral_abs).trans ((integral_mono (iX.sub iS).abs
    ((integrable_one_add_norm_pow 3).const_mul _) hpt).trans (le_of_eq ?_))
  rw [integral_const_mul, ← hI]; ring

end fixed

end JepaIsotropy
