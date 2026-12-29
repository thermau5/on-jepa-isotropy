import JepaIsotropy.EffRankSample

/-!
# The effective-rank inequality

Proof of the inequality of Koltchinskii and Lounici (2017), `EffRankInequality κ C`, with a constant
`C` that depends only on the sub-Gaussian constant `κ`.
-/

namespace JepaIsotropy

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace ENNReal

variable {q n : ℕ}

/-- If `‖D‖ > t` then `uᵀ D v > t` for some unit `u, v`. -/
lemma exists_unit_lt {D : Matrix (Fin q) (Fin q) ℝ} {t : ℝ} (ht : 0 ≤ t) (h : t < ‖D‖) :
    ∃ u v : EuclideanSpace ℝ (Fin q), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      t < WithLp.ofLp u ⬝ᵥ (D *ᵥ WithLp.ofLp v) := by
  by_contra! hc
  refine absurd h (not_lt.2 (opNorm_le ht fun x => ?_))
  set v : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 x with hv
  set u : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (D *ᵥ x) with hu
  rw [nsq_eq_norm, nsq_eq_norm, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rcases eq_or_ne u 0 with h0 | h0
  · rw [← hu, h0, norm_zero]
    positivity
  have hv0 : v ≠ 0 := by
    intro hv0
    have : x = 0 := by simpa [hv] using hv0
    exact h0 (by simp [hu, this])
  have pu := norm_pos_iff.2 h0
  have pv := norm_pos_iff.2 hv0
  have h1 := hc (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) (norm_smul_inv_norm h0) (norm_smul_inv_norm hv0)
  rw [WithLp.ofLp_smul, WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul] at h1
  have h2 : WithLp.ofLp u ⬝ᵥ (D *ᵥ WithLp.ofLp v) = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
  rw [h2] at h1
  have h3 : ‖u‖⁻¹ * (‖v‖⁻¹ * ‖u‖ ^ 2) = ‖u‖ / ‖v‖ := by field_simp
  rw [h3, div_le_iff₀ pv] at h1
  exact h1

/-- The choice of the exponent, with `w = min √ρ 1` and `ρ = (β + ℓ) / n`. -/
lemma exponent_arith {β ℓ N K ρ w : ℝ} (hβ : 1 ≤ β) (hℓ : 0 ≤ ℓ) (hN : 0 < N) (hK : 0 ≤ K)
    (hρ : ρ = (β + ℓ) / N) (hw : w = min (√ρ) 1) :
    N * (w ^ 2 * K) + β - N * (w * ((3 + K) * (√ρ + ρ))) ≤ -ℓ - 2 := by
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hs := Real.sqrt_pos.2 hρ0
  have hss := Real.sq_sqrt hρ0.le
  have hw0 : 0 ≤ w := by rw [hw]; exact le_min hs.le zero_le_one
  have h1 : w ≤ √ρ := by rw [hw]; exact min_le_left _ _
  have h2 : ρ ≤ w * (√ρ + ρ) := by
    rcases le_total (√ρ) 1 with h | h
    · rw [hw, min_eq_left h]
      nlinarith [mul_pos hs hρ0]
    · rw [hw, min_eq_right h]
      linarith
  have h3 : w ^ 2 ≤ w * (√ρ + ρ) := by nlinarith
  have h4 : N * ρ = β + ℓ := by rw [hρ]; field_simp
  have h5 : N * (w ^ 2 * K) ≤ N * (w * (√ρ + ρ) * K) := by gcongr
  have h6 := mul_le_mul_of_nonneg_left h2 hN.le
  nlinarith

section Sample

variable {Ω₀ Ω : Type} [MeasurableSpace Ω₀] [MeasurableSpace Ω] {μ₀ : Measure Ω₀}
  {μ : Measure Ω} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
  {U0 : Ω₀ → Fin q → ℝ} {U : Fin n → Ω → Fin q → ℝ} {κ : NNReal}

omit [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] in
/-- The integrand is jointly measurable. -/
lemma aemeasurable_integrand (hn : 0 < n) (hS : IsSample μ₀ μ U0 U) (r : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q))) [SFinite ν] :
    AEMeasurable (fun z : Ω × (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) =>
      ENNReal.ofReal (Real.exp (r * n * (WithLp.ofLp z.2.2 ⬝ᵥ
        (errM μ₀ U0 U z.1 *ᵥ WithLp.ofLp z.2.1))))) (μ.prod ν) := by
  have hU : ∀ i j, AEMeasurable
      (fun z : Ω × (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) => U i z.1 j)
      (μ.prod ν) := fun i j =>
    ((measurable_pi_apply j).comp_aemeasurable (hS.ident i).aemeasurable_fst).comp_fst
  have e : ∀ z : Ω × (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)),
      r * n * (WithLp.ofLp z.2.2 ⬝ᵥ (errM μ₀ U0 U z.1 *ᵥ WithLp.ofLp z.2.1))
      = r * ∑ i, ((∑ j, z.2.2 j * U i z.1 j) * (∑ j, z.2.1 j * U i z.1 j)
        - WithLp.ofLp z.2.2 ⬝ᵥ (moment μ₀ U0 U0 *ᵥ WithLp.ofLp z.2.1)) := by
    intro z
    rw [mul_assoc, n_mul_errM hn]
    rfl
  simp only [e]
  have hc : Measurable fun z : Ω × (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) =>
      WithLp.ofLp z.2.2 ⬝ᵥ (moment μ₀ U0 U0 *ᵥ WithLp.ofLp z.2.1) :=
    ((continuous_bilin _).comp continuous_swap).measurable.comp measurable_snd
  have hy : ∀ j, Measurable
      fun z : Ω × (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) => z.2.2 j := by
    intro j; fun_prop
  have hx : ∀ j, Measurable
      fun z : Ω × (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) => z.2.1 j := by
    intro j; fun_prop
  refine (Real.measurable_exp.comp_aemeasurable (AEMeasurable.const_mul ?_ r)).ennreal_ofReal
  refine Finset.aemeasurable_fun_sum _ fun i _ => ?_
  exact ((Finset.aemeasurable_fun_sum _ fun j _ => (hy j).aemeasurable.mul (hU i j)).mul
    (Finset.aemeasurable_fun_sum _ fun j _ => (hx j).aemeasurable.mul (hU i j))).sub
    hc.aemeasurable

/-- The case `M ≠ 0`. -/
lemma tail_of_pos (hn : 0 < n) (hU : IsSubGaussian κ μ₀ U0) (hS : IsSample μ₀ μ U0 U)
    (hL : 0 < ‖moment μ₀ U0 U0‖) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    μ {ω | etaKL (48 * (κ + 1) * (3 + 2 * Real.exp 1 * sqConst)) (moment μ₀ U0 U0) n δ
      < ‖errM μ₀ U0 U ω‖} ≤ ENNReal.ofReal δ := by
  have hM := moment_posSemidef hU.memLp
  have hN : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hκ : (0 : ℝ) ≤ κ := κ.2
  set M := moment μ₀ U0 U0 with hMdef
  set K := 2 * Real.exp 1 * sqConst with hK
  have hK0 : 0 ≤ K := by have := sqConst_nonneg; positivity
  set β := effRank M with hβdef
  have hβ : 1 ≤ β := one_le_effRank hM hL
  have hβ0 : 0 < β := by linarith
  have htr : M.trace = ‖M‖ * β := by rw [hβdef, effRank]; field_simp
  set ℓ := Real.log (1 / δ) with hℓdef
  have hℓ : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  set ρ := (β + ℓ) / n with hρ
  have hρ0 : 0 < ρ := by positivity
  set w := min (√ρ) 1 with hw
  have hw0 : 0 < w := lt_min (Real.sqrt_pos.2 hρ0) one_pos
  have hw1 : w ≤ 1 := min_le_right _ _
  set τ := (κ + 1) * (6 * (‖M‖ * β)) with hτdef
  have hτ : 0 < τ := by positivity
  set r := w / (8 * τ) with hrdef
  have hr0 : 0 < r := by positivity
  have hrτ : r * (8 * τ) = w := by rw [hrdef]; field_simp
  set t := etaKL (48 * (κ + 1) * (3 + K)) M n δ with ht
  have ht' : t = 48 * (κ + 1) * (3 + K) * ‖M‖ * (√ρ + ρ) := by rw [ht, etaKL]
  have ht0 : 0 ≤ t := by rw [ht']; positivity
  set γ := stdGaussian (EuclideanSpace ℝ (Fin q)) with hγ
  set A := ellip M (6 * (‖M‖ * β)) with hA
  have hAm : MeasurableSet A := measurableSet_ellip _ _
  set F : Ω × (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.exp (r * n * (WithLp.ofLp z.2.2 ⬝ᵥ
        (errM μ₀ U0 U z.1 *ᵥ WithLp.ofLp z.2.1)))) with hF
  set ν := (γ.restrict A).prod (γ.restrict A) with hν
  have hFm : AEMeasurable F (μ.prod ν) := aemeasurable_integrand hn hS r ν
  -- the expectation
  have hE : ∫⁻ ω, ∫⁻ z, F (ω, z) ∂ν ∂μ ≤ ENNReal.ofReal (Real.exp (n * (w ^ 2 * K))) := by
    rw [lintegral_lintegral_swap (f := fun ω z => F (ω, z)) hFm]
    calc ∫⁻ z, ∫⁻ ω, F (ω, z) ∂μ ∂ν
        ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (n * (w ^ 2 * K))) ∂ν := by
          rw [hν, Measure.prod_restrict]
          refine setLIntegral_mono' (hAm.prod hAm) fun z hz => ?_
          have h1 := exp_moment_le hn hU hS hτ (x := WithLp.ofLp z.2) (y := WithLp.ofLp z.1)
            (mul_le_mul_of_nonneg_left hz.2 (by linarith))
            (mul_le_mul_of_nonneg_left hz.1 (by linarith)) (r := r)
            (by rw [abs_of_pos hr0, hrτ]; exact hw1)
          rw [hrτ] at h1
          exact h1
      _ = ENNReal.ofReal (Real.exp (n * (w ^ 2 * K))) * ν Set.univ := lintegral_const _
      _ ≤ _ := by
          refine mul_le_of_le_one_right zero_le ?_
          rw [hν, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
          exact mul_le_one prob_le_one prob_le_one
  -- the lower bound on the event
  set ε := ENNReal.ofReal (Real.exp (r * n * β * t - β) / 4) with hε
  have hsub : {ω | t < ‖errM μ₀ U0 U ω‖} ⊆ {ω | ε ≤ ∫⁻ z, F (ω, z) ∂ν} := by
    intro ω hω
    obtain ⟨u, v, hu, hv, huv⟩ := exists_unit_lt ht0 hω
    have h1 := lower_bound hM hβ0 hL htr (errM μ₀ U0 U ω) u v hu hv (r * n)
    have hFω : Measurable fun z : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) =>
        F (ω, z) :=
      (Real.measurable_exp.comp ((((continuous_bilin (errM μ₀ U0 U ω)).comp
        continuous_swap).measurable).const_mul (r * n))).ennreal_ofReal
    rw [Set.mem_ofPred_eq, hν, lintegral_prod _ hFω.aemeasurable]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
    gcongr
  have hmk := mul_meas_ge_le_lintegral₀ (μ := μ) hFm.lintegral_prod_right' ε
  have hε0 : ε ≠ 0 := by
    rw [hε, Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  refine (measure_mono hsub).trans
    ((ENNReal.mul_le_mul_iff_right hε0 ENNReal.ofReal_ne_top).1 ((hmk.trans hE).trans ?_))
  rw [hε, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the choice of the exponent
  have har := exponent_arith hβ hℓ hN hK0 hρ hw
  have e1 : r * n * β * t = n * (w * ((3 + K) * (√ρ + ρ))) := by
    rw [ht', hrdef, hτdef]
    field_simp
    ring
  rw [← e1] at har
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have h5 := Real.add_one_le_exp (1 : ℝ)
    have h6 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h6]
    nlinarith
  have hexp : Real.exp (-ℓ) = δ := by
    rw [hℓdef, one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  have h7 : Real.exp (n * (w ^ 2 * K)) ≤ Real.exp (r * n * β * t - β) * (δ * Real.exp (-2)) := by
    rw [← hexp, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  refine h7.trans ?_
  have h8 : Real.exp (-2) ≤ 1 / 4 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  calc _ ≤ Real.exp (r * n * β * t - β) * (δ * (1 / 4)) := by gcongr
    _ = _ := by ring

omit [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] in
/-- The case `M = 0`. -/
lemma tail_of_zero (hU : IsSubGaussian κ μ₀ U0) (hS : IsSample μ₀ μ U0 U)
    (hL : ‖moment μ₀ U0 U0‖ = 0) : μ {ω | 0 < ‖errM μ₀ U0 U ω‖} = 0 := by
  have hM : moment μ₀ U0 U0 = 0 := norm_eq_zero.1 hL
  have h0 : ∀ᵐ ω ∂μ₀, U0 ω ∈ ({0} : Set (Fin q → ℝ)) := by
    have h1 : ∀ j, ∀ᵐ ω ∂μ₀, U0 ω j = 0 := by
      intro j
      have h2 := hU (Pi.single j 1)
      rw [hM, Matrix.zero_mulVec, dotProduct_zero, Real.toNNReal_zero, mul_zero] at h2
      filter_upwards [h2.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
      simpa using hω
    filter_upwards [ae_all_iff.2 h1] with ω hω
    exact funext hω
  have h3 : ∀ i, ∀ᵐ ω ∂μ, U i ω = 0 := fun i =>
    (hS.ident i).symm.ae_mem_snd (measurableSet_singleton _) h0
  refine measure_mono_null (t := {ω | ¬ ∀ i, U i ω = 0}) (fun ω hω hc => ?_) (ae_all_iff.2 h3)
  rw [Set.mem_ofPred_eq, errM, hM, sub_zero] at hω
  have h4 : moment (empirical n) (fun i => U i ω) (fun i => U i ω) = 0 := by
    ext i j
    simp [moment, hc]
  rw [h4, norm_zero] at hω
  exact lt_irrefl _ hω

end Sample

/-- **The effective-rank inequality of Koltchinskii and Lounici (2017).**  The constant depends
only on the sub-Gaussian constant `κ`. -/
theorem effRankInequality (κ : NNReal) : ∃ C : ℝ, 1 ≤ C ∧ EffRankInequality κ C := by
  have hκ : (0 : ℝ) ≤ κ := κ.2
  have hs := sqConst_nonneg
  have hK : 0 ≤ 2 * Real.exp 1 * sqConst := by positivity
  refine ⟨48 * (κ + 1) * (3 + 2 * Real.exp 1 * sqConst), by nlinarith [mul_nonneg hκ hK], ?_⟩
  intro q n hn Ω₀ Ω _ _ μ₀ μ _ _ U0 U hU hS δ hδ hδ1
  rcases (norm_nonneg (moment μ₀ U0 U0)).eq_or_lt with h | h
  · have h1 := tail_of_zero hU hS h.symm
    rw [etaKL, ← h, mul_zero, zero_mul]
    exact (le_of_eq h1).trans zero_le
  · exact tail_of_pos hn hU hS h hδ hδ1

end JepaIsotropy
