import JepaIsotropy.SoftBalancingField

/-!
# Soft spectral balancing: the rescaled correction near a fixed task

With `x₀` the task, `B = x₀ + √v X` and `Δ = S_{c,v}(B) - B`, the rescaled correction
`W = (Δ / v + c h(x₀)) / √v` has polynomial growth in `X` uniformly in `v`, and it tends to
`-c Dh(x₀)[X]` as `v → 0`.  This is Step 2 of the proof of Theorem C.6.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder

variable {m p d : ℕ}

/-- The rule on vectors. -/
noncomputable def balRule (c v : ℝ) (x : Vec m p) : Vec m p := ofM (balance c v (toM x))

lemma norm_balRule_le (c v : ℝ) (x : Vec m p) : ‖balRule c v x‖ ≤ ‖x‖ := fn_balance_le c v (toM x)

/-- The rescaled correction `W`. -/
noncomputable def stepW (c : ℝ) (x₀ : Vec m p) (v : ℝ) (X : Vec m p) : Vec m p :=
  (√v)⁻¹ • (v⁻¹ • (balRule c v (x₀ + √v • X) - (x₀ + √v • X)) + c • balVec x₀)

/-! ### Measurability -/

lemma damp_ne_zero {c v : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v) {B : Matrix (Fin m) (Fin p) ℝ}
    (hB : B ≠ 0) : damp c v B ≠ 0 := by
  intro h
  have hr := frobSq_nonneg B
  have hs : 0 ≤ balT c v (frobSq B) / frobSq B := by rw [balT]; positivity
  have h1 := Matrix.nonsing_inv_mul _ (dampRoot_det hs B)
  have h2 := congrArg (· * dampRoot (balT c v (frobSq B) / frobSq B) B) h
  simp only [damp, Matrix.zero_mul] at h2
  rw [Matrix.mul_assoc, h1, Matrix.mul_one] at h2
  exact hB h2

lemma bal_continuous_toM : Continuous (toM : Vec m p → Matrix (Fin m) (Fin p) ℝ) :=
  continuous_matrix fun i j => by simp only [toM_apply]; fun_prop

lemma bal_continuous_ofM : Continuous (ofM : Matrix (Fin m) (Fin p) ℝ → Vec m p) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun q => continuous_id.matrix_elem q.1 q.2)

lemma continuousAt_inv {X : Type*} [TopologicalSpace X] {A : X → Matrix (Fin p) (Fin p) ℝ} {x : X}
    (hA : ContinuousAt A x) (h : IsUnit (A x).det) : ContinuousAt (fun y => (A y)⁻¹) x := by
  have h1 : Continuous fun B : Matrix (Fin p) (Fin p) ℝ => B.det := continuous_id.matrix_det
  have h2 : Continuous fun B : Matrix (Fin p) (Fin p) ℝ => B.adjugate := continuous_id.matrix_adjugate
  have h3 : ContinuousAt (fun B : Matrix (Fin p) (Fin p) ℝ => B⁻¹) (A x) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (h1.continuousAt.inv₀ h.ne_zero).smul h2.continuousAt
  exact ContinuousAt.comp (f := A) h3 hA

/-- The root as a function of `x`. -/
noncomputable def rootV (c v : ℝ) (x : Vec m p) : Matrix (Fin p) (Fin p) ℝ :=
  dampRoot (balT c v (frobSq (toM x)) / frobSq (toM x)) (toM x)

lemma balT_div_nonneg {c v : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v) (y : Vec m p) :
    0 ≤ balT c v (frobSq (toM y)) / frobSq (toM y) := by
  have := frobSq_nonneg (toM y)
  rw [balT]; positivity

lemma continuousAt_rootV {c v : ℝ} (hc : 0 ≤ c) (hv : 0 < v) {x : Vec m p} (hx : x ≠ 0) :
    ContinuousAt (rootV c v) x := by
  have hr : ∀ y : Vec m p, frobSq (toM y) = ‖y‖ ^ 2 := fun y => (norm_sq_eq y).symm
  have hx0 : ‖x‖ ^ 2 ≠ 0 := by positivity
  have hn : ContinuousAt (fun y : Vec m p => ‖y‖ ^ 2) x := (continuous_norm.pow 2).continuousAt
  have hw : ContinuousAt (fun y : Vec m p => balT c v (frobSq (toM y)) / frobSq (toM y)) x := by
    have e : (fun y : Vec m p => balT c v (frobSq (toM y)) / frobSq (toM y))
        = fun y : Vec m p => 2 * c * v / (‖y‖ ^ 2 + v) / ‖y‖ ^ 2 := by
      funext y; rw [hr, balT]
    rw [e]
    have h1 : ‖x‖ ^ 2 + v ≠ 0 := by positivity
    exact (continuousAt_const.div (hn.add continuousAt_const) h1).div hn hx0
  have hG : ContinuousAt (fun y : Vec m p => 1 + (balT c v (frobSq (toM y)) / frobSq (toM y))
      • gram (toM y)) x :=
    continuousAt_const.add (hw.smul (bal_continuous_toM.matrix_transpose.matrix_mul bal_continuous_toM).continuousAt)
  have h1 : ContinuousWithinAt (CFC.sqrt : Matrix (Fin p) (Fin p) ℝ → _) {a | 0 ≤ a}
      (1 + (balT c v (frobSq (toM x)) / frobSq (toM x)) • gram (toM x)) :=
    CFC.continuousOn_sqrt _ (one_add_posDef (balT_div_nonneg hc hv.le x) _).posSemidef.nonneg
  exact h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hG, Eventually.of_forall fun y =>
    (one_add_posDef (balT_div_nonneg hc hv.le y) _).posSemidef.nonneg⟩)

/-- The damped fit as a function of `x`. -/
noncomputable def dampV (c v : ℝ) (x : Vec m p) : Vec m p := ofM (damp c v (toM x))

lemma continuousAt_dampV {c v : ℝ} (hc : 0 ≤ c) (hv : 0 < v) {x : Vec m p} (hx : x ≠ 0) :
    ContinuousAt (dampV c v) x := by
  have hSi : ContinuousAt (fun y : Vec m p => (rootV c v y)⁻¹) x :=
    continuousAt_inv (continuousAt_rootV hc hv hx) (dampRoot_det (balT_div_nonneg hc hv.le x) _)
  have hmul : Continuous fun q : Matrix (Fin m) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ =>
      ofM (q.1 * q.2) := bal_continuous_ofM.comp (continuous_fst.matrix_mul continuous_snd)
  have h1 : ContinuousAt (fun y : Vec m p => (toM y, (rootV c v y)⁻¹)) x :=
    bal_continuous_toM.continuousAt.prodMk hSi
  exact ContinuousAt.comp (f := fun y : Vec m p => (toM y, (rootV c v y)⁻¹)) hmul.continuousAt h1

lemma continuousAt_balRule {c v : ℝ} (hc : 0 ≤ c) (hv : 0 < v) {x : Vec m p} (hx : x ≠ 0) :
    ContinuousAt (balRule c v) x := by
  have hD := continuousAt_dampV hc hv hx
  have hne : dampV c v x ≠ 0 := by
    intro h
    exact damp_ne_zero hc hv.le (fun h1 : toM x = 0 => hx (congrArg ofM h1 : ofM (toM x) = ofM 0)) (congrArg toM h)
  have e : balRule c v = fun y : Vec m p => (‖y‖ / ‖dampV c v y‖) • dampV c v y := by
    funext y
    have h1 : √(frobSq (toM y)) = ‖y‖ := (fn_eq_sqrt (toM y)).symm
    have h2 : √(frobSq (damp c v (toM y))) = ‖dampV c v y‖ := (fn_eq_sqrt _).symm
    rw [balRule, balance, h1, h2]; rfl
  rw [e]
  exact (continuous_norm.continuousAt.div hD.norm (norm_ne_zero_iff.2 hne)).smul hD

lemma measurable_balRule {c v : ℝ} (hc : 0 ≤ c) (hv : 0 < v) :
    Measurable (balRule c v : Vec m p → Vec m p) :=
  measurable_of_continuousOn_compl_singleton 0 fun _ hx =>
    (continuousAt_balRule hc hv hx).continuousWithinAt

lemma measurable_stepW {c v : ℝ} (hc : 0 ≤ c) (hv : 0 < v) (x₀ : Vec m p) :
    Measurable (stepW c x₀ v) := by
  have h1 : Measurable fun X : Vec m p => x₀ + √v • X := by fun_prop
  have h2 : Measurable fun X : Vec m p => balRule c v (x₀ + √v • X) - (x₀ + √v • X) :=
    ((measurable_balRule hc hv).comp h1).sub h1
  have h3 : Measurable fun X : Vec m p =>
      v⁻¹ • (balRule c v (x₀ + √v • X) - (x₀ + √v • X)) + c • balVec x₀ :=
    (h2.const_smul v⁻¹).add_const _
  exact h3.const_smul (√v)⁻¹

/-! ### The identity for the change of the loss -/

/-- (eq:bal_split) in the rescaled variables. -/
lemma loss_identity (c : ℝ) (x₀ : Vec m p) {v : ℝ} (hv : 0 < v) (X : Vec m p) :
    ‖balRule c v (x₀ + √v • X) - x₀‖ ^ 2 = v * ‖X‖ ^ 2
      + v ^ 2 * (2 * ⟪X, stepW c x₀ v X⟫ + ‖√v • stepW c x₀ v X - c • balVec x₀‖ ^ 2)
      - v * √v * (2 * ⟪X, c • balVec x₀⟫) := by
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have hss : √v * √v = v := Real.mul_self_sqrt hv.le
  set W := stepW c x₀ v X with hW
  set a := c • balVec x₀ with ha
  have h1 : √v • W - a = v⁻¹ • (balRule c v (x₀ + √v • X) - (x₀ + √v • X)) := by
    rw [hW, stepW, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, ← ha, add_sub_cancel_right]
  have h2 : balRule c v (x₀ + √v • X) - x₀ = √v • X + v • (√v • W - a) := by
    rw [h1, smul_smul, mul_inv_cancel₀ hv.ne', one_smul]; abel
  rw [h2, @norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
    inner_sub_right X (√v • W), inner_smul_right X W, mul_pow, mul_pow, Real.norm_of_nonneg hs.le,
    Real.norm_of_nonneg hv.le, conj_trivial, sq √v, hss]
  have : 2 * (√v * (v * (√v * ⟪X, W⟫ - ⟪X, a⟫)))
      = 2 * (v * (√v * √v) * ⟪X, W⟫) - v * √v * (2 * ⟪X, a⟫) := by ring
  rw [this, hss]; ring

/-! ### Growth and limit of the rescaled correction -/

/-- Near the task, the rule is its first-order expansion with a uniform error. -/
lemma stepW_near {c : ℝ} (hc : 0 ≤ c) {x₀ : Vec m p} (hx : x₀ ≠ 0) :
    ∃ C ≥ 0, ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ X : Vec m p, ‖√v • X‖ ≤ ‖x₀‖ / 2 →
      ‖stepW c x₀ v X + (√v)⁻¹ • (c • (balVec (x₀ + √v • X) - balVec x₀))‖ ≤ C * √v := by
  have hx0 : 0 < ‖x₀‖ := norm_pos_iff.2 hx
  obtain ⟨C, hC, h⟩ := balance_expansion (m := m) (p := p) hc (half_pos hx0)
  refine ⟨C, hC, fun v hv hv1 X hX => ?_⟩
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have hss : √v * √v = v := Real.mul_self_sqrt hv.le
  set y := x₀ + √v • X with hy
  have hy1 : ‖x₀‖ / 2 ≤ fn (toM y) := by
    have h1 : ‖x₀‖ ≤ ‖y‖ + ‖√v • X‖ := by
      have : x₀ = y - √v • X := by rw [hy]; abel
      nth_rewrite 1 [this]; exact norm_sub_le _ _
    change _ ≤ ‖y‖
    linarith
  have h2 : ‖balRule c v y - y + (c * v) • balVec y‖ ≤ C * v ^ 2 := h v hv hv1 (toM y) hy1
  have e : stepW c x₀ v X + (√v)⁻¹ • (c • (balVec y - balVec x₀))
      = ((√v)⁻¹ * v⁻¹) • (balRule c v y - y + (c * v) • balVec y) := by
    rw [stepW, ← hy, smul_add ((√v)⁻¹ * v⁻¹), smul_smul _ (c * v),
      show (√v)⁻¹ * v⁻¹ * (c * v) = (√v)⁻¹ * c by field_simp]
    module
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (√v)⁻¹ * v⁻¹ * _ ≤ (√v)⁻¹ * v⁻¹ * (C * v ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C * ((√v)⁻¹ * v) := by field_simp
    _ = C * √v := by
        congr 1
        nth_rewrite 2 [← hss]
        rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

/-- `‖W‖ ≤ C (1 + ‖X‖)⁴`, uniformly in `v ≤ 1`. -/
lemma stepW_growth {c : ℝ} (hc : 0 ≤ c) {x₀ : Vec m p} (hx : x₀ ≠ 0) :
    ∃ C ≥ 0, ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ X : Vec m p, ‖stepW c x₀ v X‖ ≤ C * (1 + ‖X‖) ^ 4 := by
  have hx0 : 0 < ‖x₀‖ := norm_pos_iff.2 hx
  obtain ⟨C₁, hC₁, h₁⟩ := stepW_near hc hx
  obtain ⟨L, l, hL, -, -⟩ := hasFDerivAt_balVec hx
  obtain ⟨K, hK, hO⟩ := (hL.isBigO_sub).exists_nonneg
  rw [Asymptotics.isBigOWith_iff, Metric.eventually_nhds_iff] at hO
  obtain ⟨ε, hε, hO⟩ := hO
  set ρ := min (‖x₀‖ / 2) (ε / 2) with hρd
  have hρ : 0 < ρ := lt_min (half_pos hx0) (half_pos hε)
  set A := ‖c • balVec x₀‖ with hA
  have hA0 : 0 ≤ A := norm_nonneg _
  refine ⟨C₁ + c * K + (2 * ‖x₀‖ + 2) / ρ ^ 3 + A / ρ, by positivity, fun v hv hv1 X => ?_⟩
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have hss : √v * √v = v := Real.mul_self_sqrt hv.le
  have hs1 : √v ≤ 1 := Real.sqrt_le_one.2 hv1
  have hX := norm_nonneg X
  have hn : ‖√v • X‖ = √v * ‖X‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
  have h1X : 1 + ‖X‖ ≤ (1 + ‖X‖) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  by_cases hcase : ‖√v • X‖ ≤ ρ
  · have h2 := h₁ v hv hv1 X (hcase.trans (min_le_left _ _))
    have h3 : ‖balVec (x₀ + √v • X) - balVec x₀‖ ≤ K * (√v * ‖X‖) := by
      have h4 : dist (x₀ + √v • X) x₀ < ε := by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact (hcase.trans (min_le_right _ _)).trans_lt (half_lt_self hε)
      have h5 := hO h4
      rwa [add_sub_cancel_left, hn] at h5
    have h6 : ‖(√v)⁻¹ • (c • (balVec (x₀ + √v • X) - balVec x₀))‖ ≤ c * K * ‖X‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hc, Real.norm_of_nonneg (by positivity)]
      calc (√v)⁻¹ * (c * ‖balVec (x₀ + √v • X) - balVec x₀‖)
          ≤ (√v)⁻¹ * (c * (K * (√v * ‖X‖))) := by gcongr
        _ = c * K * ‖X‖ := by field_simp
    have h7 : ‖stepW c x₀ v X‖ ≤ C₁ * √v + c * K * ‖X‖ := by
      have e : stepW c x₀ v X = (stepW c x₀ v X
          + (√v)⁻¹ • (c • (balVec (x₀ + √v • X) - balVec x₀)))
          - (√v)⁻¹ • (c • (balVec (x₀ + √v • X) - balVec x₀)) := by abel
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add h2 h6)
    have h8 : C₁ * √v + c * K * ‖X‖ ≤ (C₁ + c * K) * (1 + ‖X‖) := by
      have a1 : C₁ * √v ≤ C₁ := mul_le_of_le_one_right hC₁ hs1
      have a2 : 0 ≤ C₁ * ‖X‖ := by positivity
      have a3 : 0 ≤ c * K := by positivity
      nlinarith
    calc _ ≤ (C₁ + c * K) * (1 + ‖X‖) := h7.trans h8
      _ ≤ (C₁ + c * K) * (1 + ‖X‖) ^ 4 := mul_le_mul_of_nonneg_left h1X (by positivity)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ (2 * ‖x₀‖ + 2) / ρ ^ 3 := by positivity
          have : 0 ≤ A / ρ := by positivity
          linarith
  · push Not at hcase
    rw [hn] at hcase
    -- `1 / √v ≤ ‖X‖ / ρ`
    have hi : (√v)⁻¹ ≤ ‖X‖ / ρ := by
      rw [le_div_iff₀ hρ, inv_mul_le_iff₀ hs]; exact hcase.le
    have hi3 : (√v)⁻¹ ^ 3 ≤ (‖X‖ / ρ) ^ 3 := pow_le_pow_left₀ (by positivity) hi 3
    have h2 : ‖balRule c v (x₀ + √v • X) - (x₀ + √v • X)‖ ≤ 2 * (‖x₀‖ + ‖X‖) := by
      have a1 := norm_balRule_le c v (x₀ + √v • X)
      have a2 := norm_add_le x₀ (√v • X)
      rw [hn] at a2
      have a3 : √v * ‖X‖ ≤ ‖X‖ := mul_le_of_le_one_left hX hs1
      refine (norm_sub_le _ _).trans ?_
      linarith
    have h3 : ‖stepW c x₀ v X‖ ≤ (√v)⁻¹ ^ 3 * (2 * (‖x₀‖ + ‖X‖)) + (√v)⁻¹ * A := by
      rw [stepW, smul_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity), ← mul_assoc,
          show (√v)⁻¹ * v⁻¹ = (√v)⁻¹ ^ 3 by nth_rewrite 2 [← hss]; rw [mul_inv]; ring]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h4 : (√v)⁻¹ ^ 3 * (2 * (‖x₀‖ + ‖X‖)) ≤ (2 * ‖x₀‖ + 2) / ρ ^ 3 * (1 + ‖X‖) ^ 4 := by
      have a1 : 2 * (‖x₀‖ + ‖X‖) ≤ (2 * ‖x₀‖ + 2) * (1 + ‖X‖) := by nlinarith
      have a2 : (‖X‖ / ρ) ^ 3 ≤ (1 + ‖X‖) ^ 3 / ρ ^ 3 := by
        rw [div_pow]; gcongr; linarith
      calc _ ≤ (1 + ‖X‖) ^ 3 / ρ ^ 3 * ((2 * ‖x₀‖ + 2) * (1 + ‖X‖)) :=
            mul_le_mul (hi3.trans a2) a1 (by positivity) (by positivity)
        _ = _ := by ring
    have h5 : (√v)⁻¹ * A ≤ A / ρ * (1 + ‖X‖) ^ 4 := by
      calc (√v)⁻¹ * A ≤ ‖X‖ / ρ * A := mul_le_mul_of_nonneg_right hi hA0
        _ = A / ρ * ‖X‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 : 0 ≤ (C₁ + c * K) * (1 + ‖X‖) ^ 4 := by positivity
    nlinarith

/-- `W → -c Dh(x₀)[X₀]` when `v → 0` and `X → X₀`. -/
lemma stepW_tendsto {c : ℝ} (hc : 0 ≤ c) {x₀ : Vec m p} (hx : x₀ ≠ 0) {L : Vec m p →L[ℝ] Vec m p}
    (hL : HasFDerivAt balVec L x₀) {ι : Type*} {l : Filter ι} {v : ι → ℝ} {X : ι → Vec m p}
    {X₀ : Vec m p} (hv : Tendsto v l (𝓝[>] 0)) (hX : Tendsto X l (𝓝 X₀)) :
    Tendsto (fun i => stepW c x₀ (v i) (X i)) l (𝓝 (-(c • L X₀))) := by
  have hx0 : 0 < ‖x₀‖ := norm_pos_iff.2 hx
  obtain ⟨C, hC, h⟩ := stepW_near hc hx
  have hpos : ∀ᶠ i in l, 0 < v i := hv.eventually self_mem_nhdsWithin
  have hv0 : Tendsto v l (𝓝 0) := hv.mono_right nhdsWithin_le_nhds
  have hs : Tendsto (fun i => √(v i)) l (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hv0
    rwa [Real.sqrt_zero] at this
  have hd : Tendsto (fun i => √(v i) • X i) l (𝓝 0) := by simpa using hs.smul hX
  have h1 : Tendsto (fun i => (√(v i))⁻¹ • (balVec (x₀ + √(v i) • X i) - balVec x₀)) l
      (𝓝 (L X₀)) := by
    refine (hasFDerivWithinAt_univ.2 hL).lim hd (Eventually.of_forall fun _ => Set.mem_univ _) ?_
    refine hX.congr' ?_
    filter_upwards [hpos] with i hi
    rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 hi).ne', one_smul]
  have h2 : Tendsto (fun i => stepW c x₀ (v i) (X i)
      + (√(v i))⁻¹ • (c • (balVec (x₀ + √(v i) • X i) - balVec x₀))) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hs.const_mul C)
    have a1 : ∀ᶠ i in l, ‖√(v i) • X i‖ < ‖x₀‖ / 2 :=
      (hd.norm.eventually_lt_const (by simpa using half_pos hx0))
    filter_upwards [hpos, a1, hv0.eventually_le_const zero_lt_one] with i b1 b2 b3
    exact h _ b1 b3 _ b2.le
  have h3 := h2.sub (h1.const_smul c)
  rw [zero_sub] at h3
  refine h3.congr fun i => ?_
  rw [smul_comm c]; abel

end JepaIsotropy
