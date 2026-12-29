import JepaIsotropy.SoftBalancingRisk

/-!
# Soft spectral balancing: the change of the risk averaged over the noise

For `v → 0` and `R → I` the change of the loss, averaged over `G` and divided by `v²`, tends to
`‖c h(T)‖² - 2 c div_T h(T)` by dominated convergence (`tendsto_meanJ`).  This replaces (eq:bal_local)
for a fixed sample Gram matrix.  `cond_change` adds a bound for the remaining `R`.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder

variable {m p d : ℕ} {t : Vec m p → Vec m p} {T : Matrix (Fin m) (Fin p) ℝ}

/-- The change of the loss divided by `v²`, without the term that is linear in `X`. -/
noncomputable def lossJ (c : ℝ) (t : Vec m p → Vec m p) (T : Matrix (Fin m) (Fin p) ℝ) (v : ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (g : Vec m p) : ℝ :=
  2 * ⟪errX t T v R g, stepW c (ofM T) v (errX t T v R g)⟫
    + ‖√v • stepW c (ofM T) v (errX t T v R g) - c • balVec (ofM T)‖ ^ 2

lemma aesm_lossJ {c : ℝ} (hc : 0 ≤ c) (ht : ∀ x, IsBest (lowRank d) x (t x)) {v : ℝ} (hv : 0 < v)
    (R : Matrix (Fin p) (Fin p) ℝ) :
    AEStronglyMeasurable (lossJ c t T v R) (stdGaussian (Vec m p)) := by
  have h1 := aesm_errX (T := T) ht hv R
  have h2 : AEStronglyMeasurable (fun g => stepW c (ofM T) v (errX t T v R g))
      (stdGaussian (Vec m p)) :=
    ((measurable_stepW hc hv (ofM T)).comp_aemeasurable h1.aemeasurable).aestronglyMeasurable
  exact ((h1.inner h2).const_mul 2).add
    (((h2.const_smul (√v)).sub aestronglyMeasurable_const).norm.pow 2)

lemma lossJ_bound {c : ℝ} (hc : 0 ≤ c) (hT0 : ofM T ≠ 0) (hT : T.rank ≤ d)
    (ht : ∀ x, IsBest (lowRank d) x (t x)) :
    ∃ K ≥ 0, ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ (R : Matrix (Fin p) (Fin p) ℝ) (g : Vec m p),
      |lossJ c t T v R g| ≤ K * (1 + 2 * ‖R⁻¹‖) ^ 8 * (1 + ‖g‖) ^ 8 := by
  obtain ⟨C, hC, h⟩ := stepW_growth hc hT0
  set a := c • balVec (ofM T) with ha
  refine ⟨2 * C + 2 * C ^ 2 + 2 * ‖a‖ ^ 2, by positivity, fun v hv hv1 R g => ?_⟩
  have hs1 : √v ≤ 1 := Real.sqrt_le_one.2 hv1
  have hs0 := Real.sqrt_nonneg v
  have hX := norm_errX_le ht hT hv R g
  rw [lossJ]
  set X := errX t T v R g with hXd
  set W := stepW c (ofM T) v X with hW
  have hWn : ‖W‖ ≤ C * (1 + ‖X‖) ^ 4 := h v hv hv1 X
  have hX0 := norm_nonneg X
  have hg := norm_nonneg g
  have hR := norm_nonneg R⁻¹
  have h1 : 1 ≤ (1 + ‖X‖) := by linarith
  have h18 : (1 + ‖X‖) * (1 + ‖X‖) ^ 4 ≤ (1 + ‖X‖) ^ 8 := by
    rw [← pow_succ']; exact pow_le_pow_right₀ h1 (by norm_num)
  have b1 : |2 * ⟪X, W⟫| ≤ 2 * C * (1 + ‖X‖) ^ 8 := by
    rw [abs_mul, abs_two]
    have := abs_real_inner_le_norm X W
    have h2 : ‖X‖ * ‖W‖ ≤ (1 + ‖X‖) * (C * (1 + ‖X‖) ^ 4) :=
      mul_le_mul (by linarith) hWn (norm_nonneg _) (by positivity)
    nlinarith
  have b2 : ‖√v • W - a‖ ^ 2 ≤ (2 * C ^ 2 + 2 * ‖a‖ ^ 2) * (1 + ‖X‖) ^ 8 := by
    have h2 : ‖√v • W - a‖ ≤ C * (1 + ‖X‖) ^ 4 + ‖a‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_smul, Real.norm_of_nonneg hs0]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans hWn
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 : (C * (1 + ‖X‖) ^ 4 + ‖a‖) ^ 2 ≤ 2 * (C * (1 + ‖X‖) ^ 4) ^ 2 + 2 * ‖a‖ ^ 2 := by
      nlinarith [sq_nonneg (C * (1 + ‖X‖) ^ 4 - ‖a‖)]
    have h5 : (C * (1 + ‖X‖) ^ 4) ^ 2 = C ^ 2 * (1 + ‖X‖) ^ 8 := by ring
    have h6 : 2 * ‖a‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 * (1 + ‖X‖) ^ 8 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
    rw [h5] at h4
    linarith
  have b3 : (1 + ‖X‖) ^ 8 ≤ (1 + 2 * ‖R⁻¹‖) ^ 8 * (1 + ‖g‖) ^ 8 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 8
    nlinarith
  calc _ ≤ |2 * ⟪X, W⟫| + |‖√v • W - a‖ ^ 2| := abs_add_le _ _
    _ ≤ 2 * C * (1 + ‖X‖) ^ 8 + (2 * C ^ 2 + 2 * ‖a‖ ^ 2) * (1 + ‖X‖) ^ 8 := by
        rw [abs_of_nonneg (sq_nonneg ‖√v • W - a‖)]; exact add_le_add b1 b2
    _ = (2 * C + 2 * C ^ 2 + 2 * ‖a‖ ^ 2) * (1 + ‖X‖) ^ 8 := by ring
    _ ≤ (2 * C + 2 * C ^ 2 + 2 * ‖a‖ ^ 2) * ((1 + 2 * ‖R⁻¹‖) ^ 8 * (1 + ‖g‖) ^ 8) := by gcongr
    _ = _ := by ring

lemma integrable_lossJ {c : ℝ} (hc : 0 ≤ c) (hT0 : ofM T ≠ 0) (hT : T.rank ≤ d)
    (ht : ∀ x, IsBest (lowRank d) x (t x)) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1)
    (R : Matrix (Fin p) (Fin p) ℝ) : Integrable (lossJ c t T v R) (stdGaussian (Vec m p)) := by
  obtain ⟨K, -, h⟩ := lossJ_bound hc hT0 hT ht
  exact ((integrable_one_add_norm_pow 8).const_mul (K * (1 + 2 * ‖R⁻¹‖) ^ 8)).mono'
    (aesm_lossJ hc ht hv R) (Eventually.of_forall fun g => h v hv hv1 R g)

/-- **(eq:bal_local)** for one Gram matrix: the limit is `‖c h(T)‖² - 2 c div_T h(T)`. -/
theorem tendsto_meanJ {c : ℝ} (hc : 0 ≤ c) (hd : 0 < d) (hT : T.rank = d)
    (ht : ∀ x, IsBest (lowRank d) x (t x)) :
    Tendsto (fun q => ∫ g, lossJ c t T q.1 q.2 g ∂(stdGaussian (Vec m p))) (limF p)
      (𝓝 (c ^ 2 * ((gram T * gram T * gram T).trace / frobSq T ^ 4
          - (gram T * gram T).trace ^ 2 / frobSq T ^ 5)
        - 2 * c * ((m + p + 1) / frobSq T
          - (d * (m + p - d) + 2) * (gram T * gram T).trace / frobSq T ^ 3))) := by
  have hT0 : ofM T ≠ 0 := by
    intro h
    have : T = 0 := congrArg toM h
    rw [this, Matrix.rank_zero] at hT; omega
  have hr : 0 < frobSq T := by
    have h1 : ‖ofM T‖ ^ 2 = frobSq T := norm_sq_eq (ofM T)
    rw [← h1]; positivity
  obtain ⟨Td, Pu, Pv, h₀, hu, hv⟩ := exists_pInv_trace hd hT
  obtain ⟨L, l, hL, -, -⟩ := hasFDerivAt_balVec hT0
  obtain ⟨iD, hD⟩ := h₀.integral_tangent_div hu hv hr hL
  obtain ⟨K, hK, hb⟩ := lossJ_bound hc hT0 hT.le ht
  have hlim : ∫ g : Vec m p, (2 * ⟪tangL Pu Pv g, -(c • L (tangL Pu Pv g))⟫
      + ‖c • balVec (ofM T)‖ ^ 2) ∂(stdGaussian (Vec m p))
      = c ^ 2 * ((gram T * gram T * gram T).trace / frobSq T ^ 4
          - (gram T * gram T).trace ^ 2 / frobSq T ^ 5)
        - 2 * c * ((m + p + 1) / frobSq T
          - (d * (m + p - d) + 2) * (gram T * gram T).trace / frobSq T ^ 3) := by
    have e : ∀ g : Vec m p, 2 * ⟪tangL Pu Pv g, -(c • L (tangL Pu Pv g))⟫
        = (-2 * c) * ⟪tangL Pu Pv g, L (tangL Pu Pv g)⟫ := fun g => by
      rw [inner_neg_right, inner_smul_right]; ring
    simp only [e]
    rw [integral_add (iD.const_mul _) (integrable_const _), integral_const_mul, hD]
    simp only [integral_const, probReal_univ, one_smul]
    rw [norm_smul, mul_pow, norm_balVec_sq hr, Real.norm_of_nonneg hc]
    ring
  rw [← hlim]
  have : (limF p).IsCountablyGenerated := by unfold limF; infer_instance
  refine tendsto_integral_filter_of_dominated_convergence
    (fun g => K * (1 + 2 * 2) ^ 8 * (1 + ‖g‖) ^ 8) ?_ ?_
    ((integrable_one_add_norm_pow 8).const_mul _) (Eventually.of_forall fun g => ?_)
  · filter_upwards [limF_eventually (p := p)] with q hq
    exact aesm_lossJ hc ht hq.1 q.2
  · filter_upwards [limF_eventually (p := p)] with q hq
    refine Eventually.of_forall fun g => (hb q.1 hq.1 hq.2.1 q.2 g).trans ?_
    have := hq.2.2.2
    gcongr
  · have hX := errX_tendsto hd hT ht h₀ g
    have hW := stepW_tendsto hc hT0 hL (limF_fst (p := p)) hX
    have hs : Tendsto (fun q : ℝ × Matrix (Fin p) (Fin p) ℝ => √q.1) (limF p) (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp
        ((limF_fst (p := p)).mono_right nhdsWithin_le_nhds)
      rwa [Real.sqrt_zero] at this
    have h1 : Tendsto (fun q => 2 * ⟪errX t T q.1 q.2 g, stepW c (ofM T) q.1 (errX t T q.1 q.2 g)⟫)
        (limF p) (𝓝 (2 * ⟪tangL Pu Pv g, -(c • L (tangL Pu Pv g))⟫)) :=
      (Filter.Tendsto.inner (𝕜 := ℝ) hX hW).const_mul 2
    have h2 := (((hs.smul hW).sub_const (c • balVec (ofM T))).norm).pow 2
    rw [zero_smul, zero_sub, norm_neg] at h2
    exact h1.add h2

/-! ### The two losses -/

/-- The loss of the ERM. -/
noncomputable def lossE (t : Vec m p → Vec m p) (T : Matrix (Fin m) (Fin p) ℝ) (v : ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (g : Vec m p) : ℝ :=
  ‖lr (1 : Matrix (Fin m) (Fin m) ℝ) R⁻¹ (t (ofM (T * R) + √v • g) - ofM (T * R))‖ ^ 2

/-- The loss of the balanced ERM. -/
noncomputable def lossB (c : ℝ) (t : Vec m p → Vec m p) (T : Matrix (Fin m) (Fin p) ℝ) (v : ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (g : Vec m p) : ℝ :=
  ‖ofM (balance c v (toM (t (ofM (T * R) + √v • g)) * R⁻¹)) - ofM T‖ ^ 2

lemma smul_errX {v : ℝ} (hv : 0 < v) (R : Matrix (Fin p) (Fin p) ℝ) (g : Vec m p) :
    √v • errX t T v R g
      = lr (1 : Matrix (Fin m) (Fin m) ℝ) R⁻¹ (t (ofM (T * R) + √v • g) - ofM (T * R)) := by
  rw [errX, map_smul, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hv).ne', one_smul]

lemma lossE_eq {v : ℝ} (hv : 0 < v) (R : Matrix (Fin p) (Fin p) ℝ) (g : Vec m p) :
    lossE t T v R g = v * ‖errX t T v R g‖ ^ 2 := by
  rw [lossE, ← smul_errX hv, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg v),
    Real.sq_sqrt hv.le]

lemma lossB_eq (c : ℝ) {v : ℝ} (hv : 0 < v) {R : Matrix (Fin p) (Fin p) ℝ} (hR : IsUnit R.det)
    (g : Vec m p) : lossB c t T v R g = lossE t T v R g + v ^ 2 * lossJ c t T v R g
      - v * √v * (2 * ⟪errX t T v R g, c • balVec (ofM T)⟫) := by
  have h1 : ofM (toM (t (ofM (T * R) + √v • g)) * R⁻¹) = ofM T + √v • errX t T v R g := by
    rw [smul_errX hv, lr_apply, Matrix.one_mul, toM_sub, toM_ofM, Matrix.sub_mul, Matrix.mul_assoc T,
      Matrix.mul_nonsing_inv _ hR, Matrix.mul_one]
    refine congrArg ofM (?_ : toM (t (ofM (T * R) + √v • g)) * R⁻¹
      = T + (toM (t (ofM (T * R) + √v • g)) * R⁻¹ - T))
    abel
  have h2 := loss_identity c (ofM T) hv (errX t T v R g)
  rw [← h1] at h2
  rw [lossE_eq hv, lossJ]
  exact h2

lemma integrable_lossE (ht : ∀ x, IsBest (lowRank d) x (t x)) (hT : T.rank ≤ d) {v : ℝ}
    (hv : 0 < v) (R : Matrix (Fin p) (Fin p) ℝ) :
    Integrable (lossE t T v R) (stdGaussian (Vec m p)) ∧
      ∫ g, lossE t T v R g ∂(stdGaussian (Vec m p))
        ≤ 4 * v * ‖R⁻¹‖ ^ 2 * ∫ g : Vec m p, (1 + ‖g‖) ^ 2 ∂(stdGaussian (Vec m p)) := by
  have e : lossE t T v R = fun g => v * ‖errX t T v R g‖ ^ 2 := funext fun g => lossE_eq hv R g
  have hi := (integrable_one_add_norm_pow (m := m) (p := p) 2).const_mul (4 * v * ‖R⁻¹‖ ^ 2)
  have hpt : ∀ g : Vec m p, v * ‖errX t T v R g‖ ^ 2 ≤ 4 * v * ‖R⁻¹‖ ^ 2 * (1 + ‖g‖) ^ 2 := by
    intro g
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_errX_le ht hT hv R g) 2
    calc v * ‖errX t T v R g‖ ^ 2 ≤ v * (2 * ‖R⁻¹‖ * ‖g‖) ^ 2 := by gcongr
      _ = 4 * v * ‖R⁻¹‖ ^ 2 * ‖g‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  have hE : Integrable (lossE t T v R) (stdGaussian (Vec m p)) := by
    rw [e]
    refine hi.mono' ((aesm_errX ht hv R).norm.pow 2 |>.const_mul v)
      (Eventually.of_forall fun g => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact hpt g
  refine ⟨hE, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hE hi fun g => by rw [e]; exact hpt g

/-- The change of the loss for one invertible `R`, with an error that is small when `v` is small
and `R` is near `I`. -/
theorem cond_change {c : ℝ} (hc : 0 ≤ c) (hd : 0 < d) (hT : T.rank = d)
    (ht : ∀ x, IsBest (lowRank d) x (t x)) {γ : ℝ}
    (hγ : Tendsto (fun q => ∫ g, lossJ c t T q.1 q.2 g ∂(stdGaussian (Vec m p))) (limF p) (𝓝 γ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v₀ > 0, ∃ K ≥ 0, ∀ v : ℝ, 0 < v → v < v₀ → ∀ R : Matrix (Fin p) (Fin p) ℝ, IsUnit R.det →
      Integrable (lossB c t T v R) (stdGaussian (Vec m p)) ∧
      ∫ g, lossB c t T v R g ∂(stdGaussian (Vec m p))
        ≤ ∫ g, lossE t T v R g ∂(stdGaussian (Vec m p))
          + v ^ 2 * (γ + ε + K * ((1 + ‖R⁻¹‖ ^ 8) * (√v + ‖R - 1‖ ^ 2))) := by
  have hT0 : ofM T ≠ 0 := by
    intro h
    have : T = 0 := congrArg toM h
    rw [this, Matrix.rank_zero] at hT; omega
  obtain ⟨K₁, hK₁, hJ⟩ := lossJ_bound hc hT0 hT.le ht
  obtain ⟨K₂, hK₂, hm⟩ := errX_mean hd hT ht (c • balVec (ofM T))
  set I := ∫ g : Vec m p, (1 + ‖g‖) ^ 8 ∂(stdGaussian (Vec m p)) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun g => by positivity
  -- the neighborhood on which the limit is attained up to `ε`
  have hev := hγ.eventually_le_const (lt_add_of_pos_right γ hε)
  rw [limF] at hev
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.eventually_prod_iff.1 hev
  obtain ⟨v₁, hv₁, hA'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hA
  obtain ⟨δ, hδ, hB'⟩ := Metric.eventually_nhds_iff.1 hB
  have hv₁' : (0 : ℝ) < v₁ := hv₁
  refine ⟨min v₁ 1, lt_min hv₁' one_pos, (K₁ * 3 ^ 8 * I + |γ|) / δ ^ 2 + 2 * K₂, by positivity,
    fun v hv hvm R hR => ?_⟩
  have hv1 : v ≤ 1 := (hvm.trans_le (min_le_right _ _)).le
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  obtain ⟨iE, -⟩ := integrable_lossE ht hT.le hv R
  have iJ := integrable_lossJ hc hT0 hT.le ht hv hv1 R
  obtain ⟨iX, hX⟩ := hm v hv R hR
  have e : lossB c t T v R = fun g => lossE t T v R g + v ^ 2 * lossJ c t T v R g
      - v * √v * (2 * ⟪errX t T v R g, c • balVec (ofM T)⟫) := funext fun g => lossB_eq c hv hR g
  have i1 : Integrable (fun g => lossE t T v R g + v ^ 2 * lossJ c t T v R g)
      (stdGaussian (Vec m p)) := iE.add (iJ.const_mul _)
  have i2 : Integrable (fun g => v * √v * (2 * ⟪errX t T v R g, c • balVec (ofM T)⟫))
      (stdGaussian (Vec m p)) := (iX.const_mul 2).const_mul _
  refine ⟨by rw [e]; exact i1.sub i2, ?_⟩
  rw [e, integral_sub i1 i2, integral_add iE (iJ.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul]
  set a := ‖R⁻¹‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  set D := ∫ g, lossJ c t T v R g ∂(stdGaussian (Vec m p)) with hD
  set S := ∫ g, ⟪errX t T v R g, c • balVec (ofM T)⟫ ∂(stdGaussian (Vec m p)) with hS
  have ha3 : a ^ 3 ≤ 1 + a ^ 8 := by
    rcases le_total a 1 with h | h
    · have := pow_le_one₀ ha0 h (n := 3); have : 0 ≤ a ^ 8 := by positivity
      linarith
    · have := pow_le_pow_right₀ h (by norm_num : 3 ≤ 8); linarith
  have ha8 : (1 + 2 * a) ^ 8 ≤ 3 ^ 8 * (1 + a ^ 8) := by
    rcases le_total a 1 with h | h
    · have h1 : (1 + 2 * a) ^ 8 ≤ 3 ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
      have : 0 ≤ a ^ 8 := by positivity
      linarith
    · have h1 : (1 + 2 * a) ^ 8 ≤ (3 * a) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
      rw [mul_pow] at h1; linarith
  have hDb : D ≤ K₁ * 3 ^ 8 * I * (1 + a ^ 8) := by
    have h1 : D ≤ ∫ g : Vec m p, K₁ * (1 + 2 * a) ^ 8 * (1 + ‖g‖) ^ 8 ∂(stdGaussian (Vec m p)) :=
      integral_mono iJ ((integrable_one_add_norm_pow 8).const_mul _)
        fun g => (le_abs_self _).trans (hJ v hv hv1 R g)
    rw [integral_const_mul, ← hI] at h1
    calc D ≤ K₁ * (1 + 2 * a) ^ 8 * I := h1
      _ ≤ K₁ * (3 ^ 8 * (1 + a ^ 8)) * I := by gcongr
      _ = _ := by ring
  -- the change without the linear term
  have hD2 : D ≤ γ + ε + (K₁ * 3 ^ 8 * I + |γ|) / δ ^ 2 * ((1 + a ^ 8) * ‖R - 1‖ ^ 2) := by
    by_cases hnear : ‖R - 1‖ < δ
    · have h1 : A v := hA' ⟨hv, hvm.trans_le (min_le_left _ _)⟩
      have h2 : B R := hB' (by rwa [dist_eq_norm])
      have h3 : D ≤ γ + ε := hAB h1 h2
      have : 0 ≤ (K₁ * 3 ^ 8 * I + |γ|) / δ ^ 2 * ((1 + a ^ 8) * ‖R - 1‖ ^ 2) := by positivity
      linarith
    · push Not at hnear
      have h1 : 1 ≤ ‖R - 1‖ ^ 2 / δ ^ 2 := by
        rw [one_le_div₀ (by positivity)]; exact pow_le_pow_left₀ hδ.le hnear 2
      have h2 : D - γ ≤ (K₁ * 3 ^ 8 * I + |γ|) * (1 + a ^ 8) := by
        have h3 := neg_abs_le γ
        have h4 : |γ| ≤ |γ| * (1 + a ^ 8) :=
          le_mul_of_one_le_right (abs_nonneg _) (by have : 0 ≤ a ^ 8 := by positivity
                                                    linarith)
        nlinarith
      have h5 : (K₁ * 3 ^ 8 * I + |γ|) / δ ^ 2 * ((1 + a ^ 8) * ‖R - 1‖ ^ 2)
          = (K₁ * 3 ^ 8 * I + |γ|) * (1 + a ^ 8) * (‖R - 1‖ ^ 2 / δ ^ 2) := by ring
      have h6 : (K₁ * 3 ^ 8 * I + |γ|) * (1 + a ^ 8)
          ≤ (K₁ * 3 ^ 8 * I + |γ|) * (1 + a ^ 8) * (‖R - 1‖ ^ 2 / δ ^ 2) :=
        le_mul_of_one_le_right (by positivity) h1
      rw [h5]; linarith
  have hS2 : -(v * √v * (2 * S)) ≤ v ^ 2 * (2 * K₂ * ((1 + a ^ 8) * √v)) := by
    have h1 : -S ≤ K₂ * v * (1 + a ^ 8) :=
      (neg_le_abs S).trans (hX.trans (mul_le_mul_of_nonneg_left ha3 (by positivity)))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (v * √v))
    calc _ = 2 * (v * √v) * -S := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  have hD3 := mul_le_mul_of_nonneg_left hD2 (sq_nonneg v)
  set K₃ := (K₁ * 3 ^ 8 * I + |γ|) / δ ^ 2 with hK₃
  have hK₃0 : 0 ≤ K₃ := by positivity
  have hx : 0 ≤ (1 + a ^ 8) * √v := by positivity
  have hy : 0 ≤ (1 + a ^ 8) * ‖R - 1‖ ^ 2 := by positivity
  have hfin : γ + ε + K₃ * ((1 + a ^ 8) * ‖R - 1‖ ^ 2) + 2 * K₂ * ((1 + a ^ 8) * √v)
      ≤ γ + ε + (K₃ + 2 * K₂) * ((1 + a ^ 8) * (√v + ‖R - 1‖ ^ 2)) := by
    nlinarith [mul_nonneg hK₃0 hx, mul_nonneg hK₂ hy]
  have := mul_le_mul_of_nonneg_left hfin (sq_nonneg v)
  linarith

end JepaIsotropy
