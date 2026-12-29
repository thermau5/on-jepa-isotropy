import JepaIsotropy.WeightedFourth

/-!
# The expected weighted loss (Lemma C.1, Part 2)

The loss is its terms of degree two to five plus a remainder of degree six.  The odd terms have
mean zero, the even ones give `Ψ` and `Φ`.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {m p d : ℕ}

/-! ### Homogeneity of the four terms -/

section homogeneous

variable (K : Matrix (Fin p) (Fin m) ℝ) (Pu : Matrix (Fin m) (Fin m) ℝ)
  (Pv : Matrix (Fin p) (Fin p) ℝ) (c : ℝ) (H : Matrix (Fin m) (Fin p) ℝ)

lemma w_tang_smul : tang Pu Pv (c • H) = c • tang Pu Pv H := by
  simp only [tang, Matrix.mul_smul, Matrix.smul_mul]
  module

lemma normal_smul : normal Pu Pv (c • H) = c • normal Pu Pv H := by
  simp only [normal, Matrix.mul_smul, Matrix.smul_mul]

lemma quad_smul : quad K Pu Pv (c • H) = c ^ 2 • quad K Pu Pv H := by
  simp only [quad, normal_smul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
  module

lemma cubic_smul : cubic K Pu Pv (c • H) = c ^ 3 • cubic K Pu Pv H := by
  simp only [cubic, cub, normal_smul, w_tang_smul, quad_smul]
  generalize tang Pu Pv H = T
  generalize quad K Pu Pv H = Q
  generalize normal Pu Pv H = D
  simp only [Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  module

lemma quartic_smul : quartic K Pu Pv (c • H) = c ^ 4 • quartic K Pu Pv H := by
  simp only [quartic, quar, normal_smul, w_tang_smul, quad_smul, cubic_smul]
  generalize tang Pu Pv H = T
  generalize quad K Pu Pv H = Q
  generalize cubic K Pu Pv H = J
  generalize normal Pu Pv H = D
  simp only [Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  module

lemma continuous_tang : Continuous (tang Pu Pv : Matrix (Fin m) (Fin p) ℝ → _) := by
  unfold tang; fun_prop

lemma continuous_normal : Continuous (normal Pu Pv : Matrix (Fin m) (Fin p) ℝ → _) := by
  unfold normal; fun_prop

lemma continuous_quad : Continuous (quad K Pu Pv) := by
  have := continuous_normal Pu Pv
  unfold quad; fun_prop

lemma continuous_cubic : Continuous (cubic K Pu Pv) := by
  have h1 := continuous_normal Pu Pv
  have h2 := continuous_tang Pu Pv
  have h3 := continuous_quad K Pu Pv
  unfold cubic cub; fun_prop

lemma continuous_quartic : Continuous (quartic K Pu Pv) := by
  have h1 := continuous_normal Pu Pv
  have h2 := continuous_tang Pu Pv
  have h3 := continuous_quad K Pu Pv
  have h4 := continuous_cubic K Pu Pv
  unfold quartic quar; fun_prop

end homogeneous

variable (R : Matrix (Fin p) (Fin p) ℝ)

lemma inner_wr (X Y : Matrix (Fin m) (Fin p) ℝ) :
    ⟪wr R X, wr R Y⟫ = (X * (R * Rᵀ) * Yᵀ).trace := by
  rw [real_inner_comm, inner_eq, wr, wr, toM_ofM, toM_ofM, Matrix.trace_mul_comm,
    Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- The inner product of two homogeneous terms is homogeneous. -/
lemma homog_inner {i j k : ℕ} {X Y : Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ}
    (hX : Continuous X) (hY : Continuous Y) (sX : ∀ (c : ℝ) H, X (c • H) = c ^ i • X H)
    (sY : ∀ (c : ℝ) H, Y (c • H) = c ^ j • Y H) (e : i + j = k) :
    w_Homog k fun x : Vec m p => ⟪wr R (X (toM x)), wr R (Y (toM x))⟫ := by
  have ht := continuous_toM (m := m) (p := p)
  refine ⟨?_, fun c x => ?_⟩
  · simp only [inner_wr]
    fun_prop
  · simp only [inner_wr, toM_smul, sX, sY, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]
    rw [← e, pow_add]; ring

section average

variable {M : Matrix (Fin m) (Fin p) ℝ} {K : Matrix (Fin p) (Fin m) ℝ}
  {Pu : Matrix (Fin m) (Fin m) ℝ} {Pv : Matrix (Fin p) (Fin p) ℝ} {κ : ℝ}

/-- The average of the terms of degree two to five is `v Ψ + v² Φ`. -/
theorem PInv.integral_low (h : PInv d M K Pu Pv κ) (hM : M.rank = d) {v : ℝ} (hv : 0 < v) :
    Integrable (fun x : Vec m p => lowLoss R K Pu Pv (√v • toM x)) (stdGaussian _) ∧
    ∫ x : Vec m p, lowLoss R K Pu Pv (√v • toM x) ∂(stdGaussian _)
      = v * (d * (R * Rᵀ).trace + (m - d) * (R * Rᵀ * Pv).trace)
        + v ^ 2 * ((m - d) * ((p - d) * (R * Rᵀ * (K * Kᵀ)).trace
            + 2 * (R * Rᵀ * (1 - Pv)).trace * (K * Kᵀ).trace)) := by
  have c1 := continuous_tang (m := m) Pu Pv
  have c2 := continuous_quad K Pu Pv
  have c3 := continuous_cubic K Pu Pv
  have c4 := continuous_quartic K Pu Pv
  have s1 : ∀ (c : ℝ) (H : Matrix (Fin m) (Fin p) ℝ), tang Pu Pv (c • H) = c ^ 1 • tang Pu Pv H :=
    fun c H => by rw [pow_one, w_tang_smul]
  have s2 := quad_smul K Pu Pv
  have s3 := cubic_smul K Pu Pv
  have s4 := quartic_smul K Pu Pv
  have h11 := homog_inner R c1 c1 s1 s1 (k := 2) rfl
  have h12 := homog_inner R c1 c2 s1 s2 (k := 3) rfl
  have h22 := homog_inner R c2 c2 s2 s2 (k := 4) rfl
  have h13 := homog_inner R c1 c3 s1 s3 (k := 4) rfl
  have h14 := homog_inner R c1 c4 s1 s4 (k := 5) rfl
  have h23 := homog_inner R c2 c3 s2 s3 (k := 5) rfl
  have g4 := h22.add (h13.const_mul 2)
  have g5 := (h14.const_mul 2).add (h23.const_mul 2)
  have g3 := h12.const_mul 2
  have hs : √v ^ 2 = v := Real.sq_sqrt hv.le
  have e : ∀ x : Vec m p, lowLoss R K Pu Pv (√v • toM x)
      = √v ^ 2 * ⟪wr R (tang Pu Pv (toM x)), wr R (tang Pu Pv (toM x))⟫
        + √v ^ 3 * (2 * ⟪wr R (tang Pu Pv (toM x)), wr R (quad K Pu Pv (toM x))⟫)
        + √v ^ 4 * (⟪wr R (quad K Pu Pv (toM x)), wr R (quad K Pu Pv (toM x))⟫
          + 2 * ⟪wr R (tang Pu Pv (toM x)), wr R (cubic K Pu Pv (toM x))⟫)
        + √v ^ 5 * (2 * ⟪wr R (tang Pu Pv (toM x)), wr R (quartic K Pu Pv (toM x))⟫
          + 2 * ⟪wr R (quad K Pu Pv (toM x)), wr R (cubic K Pu Pv (toM x))⟫) := by
    intro x
    have r1 := h11.hom √v x
    have r2 := h12.hom √v x
    have r3 := h22.hom √v x
    have r4 := h13.hom √v x
    have r5 := h14.hom √v x
    have r6 := h23.hom √v x
    simp only [toM_smul] at r1 r2 r3 r4 r5 r6
    rw [lowLoss, low, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, r1, r2, r3, r4,
      r5, r6]
    ring
  have i2 := h11.integrable.const_mul (√v ^ 2)
  have i3 := g3.integrable.const_mul (√v ^ 3)
  have i4 := g4.integrable.const_mul (√v ^ 4)
  have i5 := g5.integrable.const_mul (√v ^ 5)
  have a2 : ∫ x : Vec m p, ⟪wr R (tang Pu Pv (toM x)), wr R (tang Pu Pv (toM x))⟫
      ∂(stdGaussian _) = d * (R * Rᵀ).trace + (m - d) * (R * Rᵀ * Pv).trace := by
    simp only [inner_wr]; exact h.integral_tang _ hM
  have a4 : ∫ x : Vec m p, (⟪wr R (quad K Pu Pv (toM x)), wr R (quad K Pu Pv (toM x))⟫
      + 2 * ⟪wr R (tang Pu Pv (toM x)), wr R (cubic K Pu Pv (toM x))⟫) ∂(stdGaussian _)
      = (m - d) * ((p - d) * (R * Rᵀ * (K * Kᵀ)).trace
            + 2 * (R * Rᵀ * (1 - Pv)).trace * (K * Kᵀ).trace) := by
    rw [integral_add h22.integrable (h13.const_mul 2).integrable, integral_const_mul]
    simp only [inner_wr]
    rw [h.integral_quad _ hM, h.integral_cross]
    ring
  simp only [e]
  refine ⟨((i2.add i3).add i4).add i5, ?_⟩
  refine (integral_add ((i2.add i3).add i4) i5).trans ?_
  have q1 := integral_add (i2.add i3) i4
  have q2 := integral_add i2 i3
  refine (congrArg (· + _) (q1.trans (congrArg (· + _) q2))).trans ?_
  simp only [integral_const_mul (√v ^ 2), integral_const_mul (√v ^ 3), integral_const_mul (√v ^ 4),
    integral_const_mul (√v ^ 5)]
  rw [a2, a4, g3.integral_odd (by decide), g5.integral_odd (by decide)]
  have hs4 : √v ^ 4 = v ^ 2 := by rw [← hs, ← pow_mul, hs]
  rw [hs, hs4]
  ring

end average

/-! ### The loss -/

/-- A truncation of a shifted Gaussian matrix is measurable up to a null set. -/
lemma aemeasurable_best {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x))
    (a : Vec m p) : AEMeasurable (fun g => t (a + g)) (stdGaussian (Vec m p)) := by
  have hae : ∀ᵐ x ∂(stdGaussian (Vec m p)), DifferentiableAt ℝ (pot (lowRank d)) (a + x) := by
    have h3 : ∀ᵐ x ∂((stdGaussian (Vec m p)).map fun x => a + x),
        DifferentiableAt ℝ (pot (lowRank d)) x := by
      rw [map_shift]
      exact (withDensity_absolutelyContinuous _ _).ae_le (ae_differentiable_pot _)
    exact ae_of_ae_map (by fun_prop) h3
  refine ⟨fun g => grad (lowRank d) (a + g), (measurable_grad _).comp (by fun_prop), ?_⟩
  filter_upwards [hae] with x hx
  exact ((ht _).grad_eq hx).symm

lemma aemeasurable_scaled {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x))
    (a : Vec m p) {s : ℝ} (hs : 0 < s) :
    AEMeasurable (fun g => t (a + s • g)) (stdGaussian (Vec m p)) := by
  have h := (aemeasurable_best (d := d) (t := fun x => s⁻¹ • t (s • x)) (fun x => by
    have h := (ht (s • x)).smul (inv_pos.2 hs)
    rwa [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at h) (s⁻¹ • a)).const_smul s
  refine h.congr (Filter.Eventually.of_forall fun g => ?_)
  simp only [Pi.smul_apply, smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-- The expansion for `‖M†‖ ≤ 1`. -/
theorem weighted_expansion_one (m p d : ℕ) : ∃ C, 0 ≤ C ∧
    ∀ (M : Matrix (Fin m) (Fin p) ℝ) Md Pu Pv, M.rank = d → PInv d M Md Pu Pv 1 →
    ∀ (R : Matrix (Fin p) (Fin p) ℝ) (v : ℝ), 0 < v →
    ∀ t : Vec m p → Vec m p, (∀ x, IsBest (lowRank d) x (t x)) →
      Integrable (fun g => ‖lr (1 : Matrix (Fin m) (Fin m) ℝ) R (t (ofM M + √v • g) - ofM M)‖ ^ 2)
        (stdGaussian (Vec m p)) ∧
      |∫ g, ‖lr (1 : Matrix (Fin m) (Fin m) ℝ) R (t (ofM M + √v • g) - ofM M)‖ ^ 2
            ∂(stdGaussian (Vec m p))
          - v * (d * (R * Rᵀ).trace + (m - d) * (R * Rᵀ * Pv).trace)
          - v ^ 2 * ((m - d) * ((p - d) * (R * Rᵀ * (Md * Mdᵀ)).trace
              + 2 * (R * Rᵀ * (1 - Pv)).trace * (Md * Mdᵀ).trace))|
        ≤ C * ‖R‖ ^ 2 * v ^ 3 := by
  obtain ⟨C, hC, hb⟩ := loss_bound m p d
  have hI : 0 ≤ ∫ x : Vec m p, ‖x‖ ^ 6 ∂(stdGaussian _) := integral_nonneg fun x => by positivity
  refine ⟨C * ∫ x : Vec m p, ‖x‖ ^ 6 ∂(stdGaussian _), mul_nonneg hC hI,
    fun M K Pu Pv hM h R v hv t ht => ?_⟩
  have hsv := Real.sqrt_pos.2 hv
  have hs : √v ^ 2 = v := Real.sq_sqrt hv.le
  obtain ⟨il, el⟩ := h.integral_low R hM hv
  set f : Vec m p → ℝ :=
    fun g => ‖lr (1 : Matrix (Fin m) (Fin m) ℝ) R (t (ofM M + √v • g) - ofM M)‖ ^ 2 with hf
  have hpt : ∀ g : Vec m p, |f g - lowLoss R K Pu Pv (√v • toM g)|
      ≤ C * ‖R‖ ^ 2 * v ^ 3 * ‖g‖ ^ 6 := by
    intro g
    have hbest : IsBest (lowRank d) (ofM (M + √v • toM g)) (ofM (toM (t (ofM M + √v • g)))) :=
      ht (ofM M + √v • g)
    have h1 := hb M K Pu Pv _ _ R h (hbest.trunc hM.le)
    have e1 : wr R (toM (t (ofM M + √v • g)) - M)
        = lr (1 : Matrix (Fin m) (Fin m) ℝ) R (t (ofM M + √v • g) - ofM M) := by
      have : toM (lr (1 : Matrix (Fin m) (Fin m) ℝ) R (t (ofM M + √v • g) - ofM M))
          = (toM (t (ofM M + √v • g)) - M) * R := by
        rw [toM_lr, Matrix.one_mul, toM_sub, toM_ofM]
      exact (congrArg ofM this).symm
    have e2 : fn (√v • toM g) = √v * ‖g‖ := by
      have : ofM (√v • toM g) = √v • g := rfl
      rw [fn, this, norm_smul, Real.norm_of_nonneg hsv.le]
    rw [e1, e2, mul_pow, show √v ^ 6 = v ^ 3 by rw [← hs, ← pow_mul, hs]] at h1
    refine h1.trans (le_of_eq (by ring))
  have hfm : AEStronglyMeasurable f (stdGaussian _) := by
    have h1 := ((aemeasurable_scaled ht (ofM M) hsv).sub_const (ofM M))
    have h2 : Measurable fun y : Vec m p => ‖lr (1 : Matrix (Fin m) (Fin m) ℝ) R y‖ ^ 2 := by
      fun_prop
    exact (h2.comp_aemeasurable h1).aestronglyMeasurable
  have i6 : Integrable (fun x : Vec m p => C * ‖R‖ ^ 2 * v ^ 3 * ‖x‖ ^ 6) (stdGaussian _) :=
    (integrable_norm_pow' 6).const_mul _
  have hd : Integrable (fun g => f g - lowLoss R K Pu Pv (√v • toM g)) (stdGaussian _) :=
    Integrable.mono' i6 (hfm.sub il.aestronglyMeasurable) (Filter.Eventually.of_forall hpt)
  have hfi : Integrable f (stdGaussian _) :=
    (hd.add il).congr (Filter.Eventually.of_forall fun g => by simp)
  refine ⟨hfi, ?_⟩
  have e3 := integral_sub hfi il
  have h4 : |∫ g, (f g - lowLoss R K Pu Pv (√v • toM g)) ∂(stdGaussian _)|
      ≤ ∫ g : Vec m p, C * ‖R‖ ^ 2 * v ^ 3 * ‖g‖ ^ 6 ∂(stdGaussian _) :=
    (abs_integral_le_integral_abs).trans (integral_mono hd.abs i6 hpt)
  rw [e3, el, integral_const_mul] at h4
  rw [sub_sub]
  exact h4.trans (le_of_eq (by ring))

lemma PInv.pos {M : Matrix (Fin m) (Fin p) ℝ} {K : Matrix (Fin p) (Fin m) ℝ}
    {Pu : Matrix (Fin m) (Fin m) ℝ} {Pv : Matrix (Fin p) (Fin p) ℝ} {κ : ℝ}
    (h : PInv d M K Pu Pv κ) (hd : 0 < d) : 0 < κ := by
  by_contra hκ
  have h1 : K = 0 := norm_eq_zero.1 (le_antisymm (h.bd.trans (not_lt.1 hκ)) (norm_nonneg _))
  have h2 := h.rk
  rw [← h.hv, h1, Matrix.zero_mul, Matrix.rank_zero] at h2
  omega

/-- The pseudoinverse of `c M`. -/
lemma PInv.w_scale {M : Matrix (Fin m) (Fin p) ℝ} {K : Matrix (Fin p) (Fin m) ℝ}
    {Pu : Matrix (Fin m) (Fin m) ℝ} {Pv : Matrix (Fin p) (Fin p) ℝ} {κ : ℝ}
    (h : PInv d M K Pu Pv κ) (hκ : 0 < κ) : PInv d (κ • M) (κ⁻¹ • K) Pu Pv 1 where
  hu := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul, h.hu]
  hv := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul, h.hv]
  pu := h.pu
  pv := h.pv
  mr := by rw [Matrix.smul_mul, h.mr]
  ml := by rw [Matrix.mul_smul, h.ml]
  dl := by rw [Matrix.mul_smul, h.dl]
  dr := by rw [Matrix.smul_mul, h.dr]
  rk := h.rk
  bd := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hκ.le, inv_mul_le_iff₀ hκ, mul_one]
    exact h.bd

/-- **Lemma C.1, Part 2.**  With `Ω = R Rᵀ`, `Md Mdᵀ = V S⁻² Vᵀ`, `Pv = V Vᵀ` and `κ = 1 / σ_d(M)`,
the expected weighted loss is `v Ψ(M, Ω) + v² Φ(M, Ω)` up to `C ‖Ω‖ v³ κ⁴`, for every `v > 0`. -/
theorem weighted_expansion {m p d : ℕ} (hd : 0 < d) (_hdm : d < m) (_hdp : d < p) : ∃ C ≥ 0,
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
        ≤ C * ‖R‖ ^ 2 * v ^ 3 * κ ^ 4 := by
  obtain ⟨C, hC, hone⟩ := weighted_expansion_one m p d
  refine ⟨C, hC, fun M K Pu Pv κ hM h R v hv t ht => ?_⟩
  have hκ := h.pos hd
  have hr : (κ • M).rank = d := by
    refine le_antisymm ?_ ?_
    · exact lowRank_smul κ (ofM M) (show (toM (ofM M)).rank ≤ d from hM.le)
    · have h1 := lowRank_smul (r := (κ • M).rank) κ⁻¹ (ofM (κ • M)) (le_refl (κ • M).rank)
      have h2 : κ⁻¹ • ofM (κ • M) = ofM M := by
        have : ofM (κ • M) = κ • ofM M := rfl
        rw [this, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
      rw [h2] at h1
      exact hM.symm.le.trans h1
  obtain ⟨hi, hb⟩ := hone (κ • M) (κ⁻¹ • K) Pu Pv hr (h.w_scale hκ) R (κ ^ 2 * v) (by positivity)
    (fun x => κ • t (κ⁻¹ • x)) (fun x => by
      have h1 := (ht (κ⁻¹ • x)).smul hκ
      rwa [smul_smul, mul_inv_cancel₀ hκ.ne', one_smul] at h1)
  have hsq : √(κ ^ 2 * v) = κ * √v := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hκ.le]
  have e : ∀ g : Vec m p, ‖lr (1 : Matrix (Fin m) (Fin m) ℝ) R
      (κ • t (κ⁻¹ • (ofM (κ • M) + √(κ ^ 2 * v) • g)) - ofM (κ • M))‖ ^ 2
      = κ ^ 2 * ‖lr (1 : Matrix (Fin m) (Fin m) ℝ) R (t (ofM M + √v • g) - ofM M)‖ ^ 2 := by
    intro g
    have h0 : ofM (κ • M) = κ • ofM M := rfl
    have h1 : κ⁻¹ • (ofM (κ • M) + √(κ ^ 2 * v) • g) = ofM M + √v • g := by
      rw [h0, hsq, mul_smul, ← smul_add, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
    rw [h1, h0, ← smul_sub, map_smul, norm_smul, mul_pow, Real.norm_of_nonneg hκ.le]
  simp only [e] at hi hb
  have hκ2 : κ ^ 2 ≠ 0 := by positivity
  refine ⟨(hi.const_mul (κ ^ 2)⁻¹).congr (Filter.Eventually.of_forall fun g => ?_), ?_⟩
  · simp only
    rw [← mul_assoc, inv_mul_cancel₀ hκ2, one_mul]
  · rw [integral_const_mul] at hb
    set I := ∫ g, ‖lr (1 : Matrix (Fin m) (Fin m) ℝ) R (t (ofM M + √v • g) - ofM M)‖ ^ 2
      ∂(stdGaussian (Vec m p))
    have hKK : κ⁻¹ • K * (κ⁻¹ • K)ᵀ = (κ ^ 2)⁻¹ • (K * Kᵀ) := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      rw [sq, mul_inv]
    rw [hKK] at hb
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hb
    set a := (R * Rᵀ).trace
    set b := (R * Rᵀ * Pv).trace
    set c := (R * Rᵀ * (K * Kᵀ)).trace
    set c' := (R * Rᵀ * (1 - Pv)).trace
    set k := (K * Kᵀ).trace
    have e5 : κ ^ 2 * I - κ ^ 2 * v * (d * a + (m - d) * b)
        - (κ ^ 2 * v) ^ 2 * ((m - d) * ((p - d) * ((κ ^ 2)⁻¹ * c) + 2 * c' * ((κ ^ 2)⁻¹ * k)))
        = κ ^ 2 * (I - v * (d * a + (m - d) * b)
          - v ^ 2 * ((m - d) * ((p - d) * c + 2 * c' * k))) := by
      field_simp
    rw [e5, abs_mul, abs_of_nonneg (by positivity : 0 ≤ κ ^ 2)] at hb
    refine le_of_mul_le_mul_left (hb.trans (le_of_eq ?_)) (by positivity : 0 < κ ^ 2)
    ring

end JepaIsotropy
