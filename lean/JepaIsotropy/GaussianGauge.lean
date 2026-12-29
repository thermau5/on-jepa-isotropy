import JepaIsotropy.Entropy

/-!
# Gaussian embeddings

Theorem 4.6, Corollary 4.7 and the Gaussian claim of Proposition 4.8.  The gauge of Theorem 4.6
is built from distribution functions: `ℝ^d` is Borel isomorphic to `ℝ`, and on `ℝ` the map
`Q_γ ∘ F_ρ` sends an atomless distribution `ρ` to `γ`, with inverse `Q_ρ ∘ F_γ` almost everywhere,
where `F` is the distribution function and `Q` the quantile function.
-/

namespace JepaIsotropy

open Matrix Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal MatrixOrder

/-! ### Quantile functions -/

section Quantile

/-- The quantile function of a distribution on `ℝ`, and `0` outside `(0, 1)`. -/
noncomputable def quant (ρ : Measure ℝ) (t : ℝ) : ℝ :=
  open Classical in if t ∈ Set.Ioo (0 : ℝ) 1 then sInf {x | t ≤ cdf ρ x} else 0

variable (ρ : Measure ℝ)

lemma quant_le_iff {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    quant ρ t ≤ x ↔ t ≤ cdf ρ x := by
  rw [quant, ite_eq_left ht]
  have hne : {x | t ≤ cdf ρ x}.Nonempty := by
    obtain ⟨y, hy⟩ := ((tendsto_cdf_atTop ρ).eventually (lt_mem_nhds ht.2)).exists
    exact ⟨y, hy.le⟩
  have hbd : BddBelow {x | t ≤ cdf ρ x} := by
    obtain ⟨y, hy⟩ := ((tendsto_cdf_atBot ρ).eventually (gt_mem_nhds ht.1)).exists
    refine ⟨y, fun z hz => ?_⟩
    by_contra h
    exact absurd (lt_of_le_of_lt (le_trans hz (monotone_cdf ρ (not_le.1 h).le)) hy) (lt_irrefl _)
  refine ⟨fun h => ?_, fun h => csInf_le hbd h⟩
  refine le_trans ?_ (monotone_cdf ρ h)
  rw [← StieltjesFunction.iInf_Ioi_eq]
  refine le_ciInf fun r => ?_
  obtain ⟨z, hz, hzr⟩ := exists_lt_of_csInf_lt hne r.2
  exact le_trans hz (monotone_cdf ρ hzr.le)

lemma measurable_quant : Measurable (quant ρ) := by
  refine measurable_of_Iic fun x => ?_
  have e : quant ρ ⁻¹' Set.Iic x = (Set.Ioo 0 1 ∩ Set.Iic (cdf ρ x))
      ∪ ((Set.Ioo 0 1)ᶜ ∩ {_t | (0 : ℝ) ≤ x}) := by
    ext t
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · have := quant_le_iff ρ ht x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff, ht, true_and,
        Set.mem_compl_iff, not_true, false_and, or_false, this]
    · have h0 : quant ρ t = 0 := by rw [quant, ite_eq_right ht]
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff, ht, false_and,
        Set.mem_compl_iff, not_false_iff, true_and, false_or, h0]
      rfl
  rw [e]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (measurableSet_Ioo.compl.inter (MeasurableSet.const _))

variable [IsProbabilityMeasure ρ] [NullSingletonClass ρ]

/-- Without atoms, `F(Q(t)) = t`. -/
lemma cdf_quant {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : cdf ρ (quant ρ t) = t := by
  refine le_antisymm ?_ ((quant_le_iff ρ ht _).1 le_rfl)
  set a := quant ρ t with ha
  have h1 : (cdf ρ).measure {a} = 0 := by rw [measure_cdf]; exact measure_singleton a
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at h1
  have h2 : Function.leftLim (cdf ρ) a ≤ t := by
    refine le_of_tendsto ((monotone_cdf ρ).tendsto_leftLim a) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    by_contra h
    exact absurd ((quant_le_iff ρ ht x).2 (not_le.1 h).le) (not_le.2 hx)
  linarith

lemma measure_cdf_lt {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ρ {x | cdf ρ x < t} = ENNReal.ofReal t := by
  have e : {x | cdf ρ x < t} = Set.Iio (quant ρ t) := by
    ext x
    rw [Set.mem_Iio, ← not_le, quant_le_iff ρ ht, not_le]
    rfl
  rw [e, measure_congr Iio_ae_eq_Iic, ← ofReal_cdf, cdf_quant ρ ht]

/-- `F(x)` is uniform on `[0, 1]`. -/
lemma measure_cdf_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ρ {x | cdf ρ x ≤ s} = ENNReal.ofReal s := by
  rcases eq_or_lt_of_le hs.2 with rfl | h1
  · rw [show {x | cdf ρ x ≤ 1} = Set.univ from Set.eq_univ_of_forall fun x => cdf_le_one ρ x]
    simp
  refine le_antisymm ?_ ?_
  · have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal t) (𝓝[>] s) (𝓝 (ENNReal.ofReal s)) :=
      (ENNReal.continuous_ofReal.tendsto s).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT h1] with t ht
    rw [← measure_cdf_lt ρ ⟨lt_of_le_of_lt hs.1 ht.1, ht.2⟩]
    exact measure_mono fun x hx => lt_of_le_of_lt hx ht.1
  · rcases eq_or_lt_of_le hs.1 with rfl | h0
    · simp
    · rw [← measure_cdf_lt ρ ⟨h0, h1⟩]
      exact measure_mono fun x hx => le_of_lt (show cdf ρ x < s from hx)

lemma ae_cdf_ne (c : ℝ) : ∀ᵐ x ∂ρ, cdf ρ x ≠ c := by
  have key : ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ c, ρ {x | cdf ρ x = c} ≤ ENNReal.ofReal s ∨ s < c := by
    intro s hs c
    by_cases h : c ≤ s
    · left
      rw [← measure_cdf_le ρ ⟨hs.1, hs.2.le⟩]
      exact measure_mono fun x (hx : _ = _) => hx.trans_le h
    · exact Or.inr (not_le.1 h)
  rw [ae_iff]
  simp only [not_not]
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [show {x | cdf ρ x = c} = ∅ from Set.eq_empty_of_forall_notMem fun x (hx : _ = _) =>
      absurd (cdf_nonneg ρ x) (by rw [hx]; exact not_le.2 hc)]
    exact measure_empty
  · have h := (key 0 ⟨le_rfl, one_pos⟩ 0).resolve_right (lt_irrefl _)
    simpa using h
  by_cases hc1 : c ≤ 1
  · -- the event lies between the levels `s` and `c`, for every `s < c`
    have hle : ∀ s ∈ Set.Ioo 0 c, ρ {x | cdf ρ x = c} ≤ ENNReal.ofReal (c - s) := by
      intro s hs
      have hm : MeasurableSet {x | cdf ρ x ≤ s} :=
        measurableSet_le (monotone_cdf ρ).measurable measurable_const
      have hdis : Disjoint {x | cdf ρ x = c} {x | cdf ρ x ≤ s} :=
        Set.disjoint_left.2 fun x (hx : cdf ρ x = c) (hx' : cdf ρ x ≤ s) => by
          rw [hx] at hx'; exact absurd hs.2 (not_lt.2 hx')
      have h1 : ρ {x | cdf ρ x = c} + ENNReal.ofReal s ≤ ENNReal.ofReal c := by
        rw [← measure_cdf_le ρ ⟨hs.1.le, hs.2.le.trans hc1⟩, ← measure_union hdis hm,
          ← measure_cdf_le ρ ⟨hc.le, hc1⟩]
        refine measure_mono (Set.union_subset (fun x (hx : _ = _) => hx.le) fun x hx => ?_)
        exact le_trans hx hs.2.le
      rw [ENNReal.ofReal_sub _ hs.1.le]
      exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top h1
    have hlim : Tendsto (fun s : ℝ => ENNReal.ofReal (c - s)) (𝓝[<] c) (𝓝 0) := by
      have : Continuous fun s : ℝ => ENNReal.ofReal (c - s) :=
        ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)
      have h := (this.tendsto c).mono_left (nhdsWithin_le_nhds (s := Set.Iio c))
      simpa using h
    refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
    filter_upwards [Ioo_mem_nhdsLT hc] with s hs using hle s hs
  · rw [show {x | cdf ρ x = c} = ∅ from Set.eq_empty_of_forall_notMem fun x (hx : _ = _) =>
      absurd (cdf_le_one ρ x) (by rw [hx]; exact hc1)]
    exact measure_empty

lemma ae_cdf_mem : ∀ᵐ x ∂ρ, cdf ρ x ∈ Set.Ioo (0 : ℝ) 1 := by
  filter_upwards [ae_cdf_ne ρ 0, ae_cdf_ne ρ 1] with x h0 h1
  exact ⟨lt_of_le_of_ne (cdf_nonneg ρ x) h0.symm, lt_of_le_of_ne (cdf_le_one ρ x) h1⟩

/-- `Q(F(x)) = x` almost everywhere. -/
lemma ae_quant_cdf : ∀ᵐ x ∂ρ, quant ρ (cdf ρ x) = x := by
  have h := ae_all_iff.2 fun q : ℚ => ae_cdf_ne ρ (cdf ρ q)
  filter_upwards [h, ae_cdf_mem ρ] with x hx h01
  refine le_antisymm ((quant_le_iff ρ h01 x).2 le_rfl) ?_
  by_contra hlt
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hx q (le_antisymm ((quant_le_iff ρ h01 q).1 hq1.le) (monotone_cdf ρ hq2.le))

/-- `Q_γ ∘ F_ρ` sends `ρ` to `γ`. -/
lemma map_quant_cdf (γ : Measure ℝ) [IsProbabilityMeasure γ] :
    ρ.map (fun x => quant γ (cdf ρ x)) = γ := by
  have hm : Measurable fun x => quant γ (cdf ρ x) :=
    (measurable_quant γ).comp (monotone_cdf ρ).measurable
  have := (Measure.isProbabilityMeasure_map_iff (μ := ρ) hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_Iic _ _ fun y => ?_
  rw [Measure.map_apply hm measurableSet_Iic, ← ofReal_cdf,
    ← measure_cdf_le ρ ⟨cdf_nonneg γ y, cdf_le_one γ y⟩]
  refine measure_congr ?_
  filter_upwards [ae_cdf_mem ρ] with x hx
  exact quant_le_iff γ hx y

end Quantile

/-! ### Transport between atomless distributions -/

/-- Two atomless distributions on a standard Borel space are related by a measurable map with an
almost everywhere inverse. -/
theorem exists_transport {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    (ν γ : Measure α) [IsProbabilityMeasure ν] [IsProbabilityMeasure γ]
    [NullSingletonClass ν] [NullSingletonClass γ] :
    ∃ G Ginv : α → α, Measurable G ∧ Measurable Ginv ∧ ν.map G = γ ∧
      (∀ᵐ x ∂ν, Ginv (G x) = x) ∧ ∀ᵐ y ∂γ, G (Ginv y) = y := by
  have hunc : ¬ Countable α := fun h => by
    have h1 := (Set.countable_univ (α := α)).measure_zero ν
    simp at h1
  have hR : ¬ Countable ℝ := not_countable
  let e : α ≃ᵐ ℝ := PolishSpace.measurableEquivOfNotCountable hunc hR
  have hprob : ∀ (κ : Measure α) [IsProbabilityMeasure κ], IsProbabilityMeasure (κ.map e) :=
    fun κ _ => (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance
  have hatom : ∀ (κ : Measure α) [NullSingletonClass κ], NullSingletonClass (κ.map e) :=
    fun κ _ => ⟨fun x => by
    rw [e.map_apply]
    exact (Set.subsingleton_singleton.preimage e.injective).measure_zero κ⟩
  have i1 := hprob ν
  have i2 := hprob γ
  have i3 := hatom ν
  have i4 := hatom γ
  set ρ := ν.map e with hρ
  set κ := γ.map e with hκ
  let g : ℝ → ℝ := fun x => quant κ (cdf ρ x)
  let g' : ℝ → ℝ := fun x => quant ρ (cdf κ x)
  have hg : Measurable g := (measurable_quant κ).comp (monotone_cdf ρ).measurable
  have hg' : Measurable g' := (measurable_quant ρ).comp (monotone_cdf κ).measurable
  have hinv : ∀ᵐ x ∂ρ, g' (g x) = x := by
    filter_upwards [ae_cdf_mem ρ, ae_quant_cdf ρ] with x h1 h2
    change quant ρ (cdf κ (quant κ (cdf ρ x))) = x
    rw [cdf_quant κ h1, h2]
  have hG : Measurable fun x => e.symm (g (e x)) := e.symm.measurable.comp (hg.comp e.measurable)
  have hG' : Measurable fun x => e.symm (g' (e x)) :=
    e.symm.measurable.comp (hg'.comp e.measurable)
  have hmap : ν.map (fun x => e.symm (g (e x))) = γ := by
    have h1 : ν.map (fun x => e.symm (g (e x))) = ((ν.map e).map g).map e.symm := by
      rw [Measure.map_map hg e.measurable, Measure.map_map e.symm.measurable
        (hg.comp e.measurable)]
      rfl
    rw [h1, ← hρ, show ρ.map g = κ from map_quant_cdf ρ κ, hκ, e.map_symm_map]
  have hl : ∀ᵐ x ∂ν, e.symm (g' (e (e.symm (g (e x))))) = x := by
    filter_upwards [ae_of_ae_map e.measurable.aemeasurable hinv] with x hx
    rw [e.apply_symm_apply, hx, e.symm_apply_apply]
  refine ⟨_, _, hG, hG', hmap, hl, ?_⟩
  have hs : MeasurableSet {y | e.symm (g (e (e.symm (g' (e y))))) = y} :=
    measurableSet_eq_fun (hG.comp hG') measurable_id
  conv => enter [2]; rw [← hmap]
  rw [ae_map_iff hG.aemeasurable hs]
  filter_upwards [hl] with x hx
  exact congrArg (fun y => e.symm (g (e y))) hx

/-! ### Theorem 4.6 -/

variable {m p d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma measurable_mulVec_const {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    Measurable fun x : Fin b → ℝ => M *ᵥ x := by
  simp only [measurable_pi_iff, Matrix.mulVec, dotProduct]
  fun_prop

/-- For every absolutely continuous distribution on `ℝ^d` there is a measurable map to `N(0, I)`
with an almost everywhere inverse. -/
theorem exists_gaussianizing (ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν]
    (hν : ν ≪ volume) : ∃ G Ginv : (Fin d → ℝ) → Fin d → ℝ, Measurable G ∧ Measurable Ginv ∧
      ν.map G = normalLaw 0 1 ∧ (∀ᵐ x ∂ν, Ginv (G x) = x) ∧
        ∀ᵐ y ∂(normalLaw (0 : Fin d → ℝ) 1), G (Ginv y) = y := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨id, id, measurable_id, measurable_id, ?_, by simp, by simp⟩
    rw [Measure.map_id]
    ext s _
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · rw [Subsingleton.eq_univ_of_nonempty hs, measure_univ, measure_univ]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 : NullSingletonClass ν := ⟨fun x => hν (measure_singleton x)⟩
  have h2 : NullSingletonClass (normalLaw (0 : Fin d → ℝ) 1) := ⟨fun x => by
    rw [normal_eq_withDensity 0 Matrix.PosDef.one]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩
  exact exists_transport ν (normalLaw 0 1)

variable {Z : Ω → Fin p → ℝ} {R V : Matrix (Fin p) (Fin p) ℝ}

/-- **Theorem 4.6 (subsumption of Gaussian isotropy).**  `((cols V hd)ᵀ * R⁻¹) *ᵥ Z` is the SVD
coordinate of the whitened context.  If its distribution is absolutely continuous, there is a
gauge `G`, with almost everywhere inverse `Ginv`, whose embedding is `N(0, I)` and whose
encoder-predictor pair realizes the rank-`d` prediction. -/
theorem subsumes_gaussian_isotropy [IsProbabilityMeasure μ] (T : Matrix (Fin m) (Fin p) ℝ)
    (hd : d ≤ p) (hZ : AEMeasurable Z μ)
    (hac : μ.map (fun ω => ((cols V hd)ᵀ * R⁻¹) *ᵥ Z ω) ≪ volume) :
    ∃ G Ginv : (Fin d → ℝ) → Fin d → ℝ, Measurable G ∧ Measurable Ginv ∧
      (∀ᵐ u ∂(μ.map fun ω => ((cols V hd)ᵀ * R⁻¹) *ᵥ Z ω), Ginv (G u) = u) ∧
      (∀ᵐ x ∂(normalLaw (0 : Fin d → ℝ) 1), G (Ginv x) = x) ∧
      μ.map (fun ω => encoder G V R hd (Z ω)) = normalLaw 0 1 ∧
      ∀ᵐ ω ∂μ, predictor Ginv T V hd (encoder G V R hd (Z ω)) = rrr T V R d *ᵥ Z ω := by
  have hX : AEMeasurable (fun ω => ((cols V hd)ᵀ * R⁻¹) *ᵥ Z ω) μ :=
    (measurable_mulVec_const _).comp_aemeasurable hZ
  have := (Measure.isProbabilityMeasure_map_iff hX).2 ‹_›
  obtain ⟨G, Ginv, hG, hGinv, hmap, hl, hr⟩ := exists_gaussianizing _ hac
  refine ⟨G, Ginv, hG, hGinv, hl, hr, ?_, gauge_invariance T hd (ae_of_ae_map hX hl)⟩
  rw [← hmap, AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hX]
  rfl

/-! ### Linear images of normal vectors -/

/-- A linear image of `N(m, S)` is `N(A m, A S Aᵀ)`. -/
theorem normal_map_mulVec {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℝ)
    {S : Matrix (Fin b) (Fin b) ℝ} (hS : S.PosSemidef) :
    (normalLaw v S).map (fun x => A *ᵥ x) = normalLaw (A *ᵥ v) (A * S * Aᵀ) := by
  have hS' : (A * S * Aᵀ).PosSemidef := by
    have h := hS.mul_mul_conjTranspose_same A
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hA := measurable_mulVec_const A
  let f : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a) :=
    fun x => WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)
  have hf : Measurable f := by
    have h1 : Measurable fun x : EuclideanSpace ℝ (Fin b) => A *ᵥ WithLp.ofLp x :=
      hA.comp (by fun_prop)
    exact (WithLp.measurable_toLp 2 _).comp h1
  have key : (multivariateGaussian (WithLp.toLp 2 v) S).map f
      = multivariateGaussian (WithLp.toLp 2 (A *ᵥ v)) (A * S * Aᵀ) := by
    have := (Measure.isProbabilityMeasure_map_iff
      (μ := multivariateGaussian (WithLp.toLp 2 v) S) hf.aemeasurable).2 inferInstance
    refine Measure.ext_of_charFun ?_
    ext t
    have hin : ∀ x : EuclideanSpace ℝ (Fin b),
        inner ℝ (f x) t = inner ℝ x (WithLp.toLp 2 (Aᵀ *ᵥ WithLp.ofLp t)) := by
      intro x
      simp only [f, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    have h1 : charFun ((multivariateGaussian (WithLp.toLp 2 v) S).map f) t
        = charFun (multivariateGaussian (WithLp.toLp 2 v) S)
          (WithLp.toLp 2 (Aᵀ *ᵥ WithLp.ofLp t)) := by
      rw [charFun_apply, charFun_apply, integral_map hf.aemeasurable (by fun_prop)]
      simp only [hin]
    rw [h1, charFun_multivariateGaussian hS, charFun_multivariateGaussian hS']
    have h2 : inner ℝ (WithLp.toLp 2 (Aᵀ *ᵥ WithLp.ofLp t)) (WithLp.toLp 2 v : EuclideanSpace ℝ _)
        = inner ℝ t (WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℝ (Fin a)) := by
      rw [real_inner_comm, ← hin, real_inner_comm]
    have h3 : (Aᵀ *ᵥ WithLp.ofLp t) ⬝ᵥ S *ᵥ (Aᵀ *ᵥ WithLp.ofLp t)
        = WithLp.ofLp t ⬝ᵥ (A * S * Aᵀ) *ᵥ WithLp.ofLp t := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h2]
    simp only [h3]
  rw [normalLaw, normalLaw, ← key, Measure.map_map hA (by fun_prop),
    Measure.map_map (by fun_prop) hf]
  rfl

/-- **Corollary 4.7 (linear-Gaussian special case).**  If `Z ∼ N(0, Σ)` with `Σ = R Rᵀ`, the
identity is a gauge for Theorem 4.6: the encoder `V_dᵀ Σ^{-1/2}` and the predictor `U S = T V_d` are
linear, the embedding is `N(0, I)`, and the pair realizes the rank-`d` prediction. -/
theorem linear_gauss (T : Matrix (Fin m) (Fin p) ℝ) (hd : d ≤ p) (hZ : AEMeasurable Z μ)
    (hR : IsUnit R.det) (hV : Vᵀ * V = 1) (hG : μ.map Z = normalLaw 0 (R * Rᵀ)) :
    (∀ z, encoder id V R hd z = ((cols V hd)ᵀ * R⁻¹) *ᵥ z) ∧
      (∀ u, predictor id T V hd u = (T * cols V hd) *ᵥ u) ∧
      μ.map (fun ω => encoder id V R hd (Z ω)) = normalLaw 0 1 ∧
      ∀ z, predictor id T V hd (encoder id V R hd z) = rrr T V R d *ᵥ z := by
  refine ⟨fun z => rfl, fun u => rfl, ?_, fun z => ?_⟩
  · have hS : (R * Rᵀ).PosSemidef := by
      have h := Matrix.posSemidef_self_mul_conjTranspose R
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have hw : R⁻¹ * (R * Rᵀ) * (R⁻¹)ᵀ = 1 := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR, Matrix.one_mul, ← Matrix.transpose_mul,
        Matrix.nonsing_inv_mul _ hR, Matrix.transpose_one]
    have h1 := AEMeasurable.map_map_of_aemeasurable (μ := μ)
      (measurable_mulVec_const ((cols V hd)ᵀ * R⁻¹)).aemeasurable hZ
    have h2 : (cols V hd)ᵀ * R⁻¹ * (R * Rᵀ) * ((cols V hd)ᵀ * R⁻¹)ᵀ = 1 := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose,
        show (cols V hd)ᵀ * R⁻¹ * (R * Rᵀ) * ((R⁻¹)ᵀ * cols V hd)
          = (cols V hd)ᵀ * (R⁻¹ * (R * Rᵀ) * (R⁻¹)ᵀ) * cols V hd by simp only [Matrix.mul_assoc],
        hw, Matrix.mul_one, cols_orth hV]
    rw [hG, normal_map_mulVec _ _ hS, h2, Matrix.mulVec_zero] at h1
    exact h1.symm
  · rw [predictor, encoder, id, id, Matrix.mulVec_mulVec, rrr, trunc, ← cols_mul_transpose V hd]
    simp only [Matrix.mul_assoc]

/-! ### The Gaussian claim of Proposition 4.8 -/

/-- A positive semidefinite square root of the identity is the identity. -/
lemma eq_one_of_mul_self {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef) (h : P * P = 1) :
    P = 1 := by
  have h1 : (P + 1).PosDef := Matrix.PosDef.posSemidef_add hP Matrix.PosDef.one
  have h2 : (P - 1) * (P + 1) = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_add, h, Matrix.mul_one, Matrix.one_mul]
    abel
  have h3 := congrArg (fun M => M * (P + 1)⁻¹) h2
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h1.det_pos.ne'),
    Matrix.mul_one, Matrix.zero_mul] at h3
  exact sub_eq_zero.1 h3

/-- **Proposition 4.8, Gaussian claim.**  At a stationary point of weight-decayed training, if
`Uᵀ W A Z ∼ N(0, I)` for an orthonormal basis `U` of `col(W)`, then `A Z ∼ N(0, I)`. -/
theorem weight_decay_gaussian [IsProbabilityMeasure μ] (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 μ)
    (h0 : ∀ j, ∫ ω, Z ω j ∂μ = 0) (hRR : R * Rᵀ = moment μ Z Z) {n : ℕ} (K : ℕ)
    (Ys : Fin n → Fin m → ℝ) (Zt : Fin n → Fin p → ℝ) {Reg : Matrix (Fin m) (Fin p) ℝ → ℝ}
    (hReg : open scoped Matrix.Norms.L2Operator in Differentiable ℝ Reg)
    {β : ℝ} (hβ : 0 < β) {W : Matrix (Fin m) (Fin d) ℝ} {A : Matrix (Fin d) (Fin p) ℝ}
    (h : IsStationary (wdObjective K Ys Zt Reg β) W (A * R))
    {U : Matrix (Fin m) (Fin d) ℝ} (hU : Uᵀ * U = 1)
    (hcol : LinearMap.range U.mulVecLin = LinearMap.range W.mulVecLin)
    (hN : μ.map (fun ω => (Uᵀ * W * A) *ᵥ Z ω) = normalLaw 0 1) :
    μ.map (fun ω => A *ᵥ Z ω) = normalLaw 0 1 := by
  have hZm : AEMeasurable Z μ := aemeasurable_pi_iff.2 fun j =>
    (hZ j).aestronglyMeasurable.aemeasurable
  have hb : Wᵀ * W = A * R * (A * R)ᵀ :=
    balanced_of_stationary (F := fun M => 1 / (n * K) * ∑ i, nsq (Ys i - M *ᵥ Zt i) + Reg M)
      ((loss_differentiable _ Ys Zt).add hReg) hβ h
  have hC : A * moment μ Z Z * Aᵀ = Wᵀ * W := by
    rw [hb, ← hRR, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  -- `U Uᵀ W = W`
  have hproj : U * (Uᵀ * W) = W := by
    have hex : ∀ j : Fin d, ∃ y, U *ᵥ y = W *ᵥ Pi.single j 1 := fun j => by
      have : W *ᵥ Pi.single j 1 ∈ LinearMap.range U.mulVecLin := by
        rw [hcol]; exact ⟨_, rfl⟩
      exact this
    choose y hy using hex
    have hW : W = U * (Matrix.of fun i j => y j i) := by
      ext i j
      have h1 := congrFun (hy j) i
      rw [Matrix.mulVec_single_one] at h1
      exact h1.symm
    conv_lhs => rw [hW]
    rw [← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, ← hW]
  set Q := Uᵀ * W with hQ
  have hQQ : Qᵀ * Q = Wᵀ * W := by
    rw [hQ, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← hQ, hproj]
  have hcov : (Q * Qᵀ) * (Q * Qᵀ) = 1 := by
    have h1 := cov_eq_of_normal ((measurable_mulVec_const (Q * A)).comp_aemeasurable hZm)
      Matrix.PosSemidef.one hN
    change cov μ (fun ω => (Q * A) *ᵥ Z ω) = 1 at h1
    rw [cov_mulVec hZ h0, Matrix.transpose_mul, show Q * A * moment μ Z Z * (Aᵀ * Qᵀ)
      = Q * (A * moment μ Z Z * Aᵀ) * Qᵀ by simp only [Matrix.mul_assoc], hC, ← hQQ] at h1
    rw [← h1]
    simp only [Matrix.mul_assoc]
  have hP : (Q * Qᵀ).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose Q
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hO : Qᵀ * Q = 1 := mul_eq_one_comm.1 (eq_one_of_mul_self hP hcov)
  have h2 := AEMeasurable.map_map_of_aemeasurable (μ := μ) (measurable_mulVec_const Qᵀ).aemeasurable
    ((measurable_mulVec_const (Q * A)).comp_aemeasurable hZm)
  have e : (fun x => Qᵀ *ᵥ x) ∘ (fun ω => (Q * A) *ᵥ Z ω) = fun ω => A *ᵥ Z ω := by
    funext ω
    rw [Function.comp_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hO, Matrix.one_mul]
  change (μ.map fun ω => (Q * A) *ᵥ Z ω).map _ = μ.map ((fun x => Qᵀ *ᵥ x) ∘
    (fun ω => (Q * A) *ᵥ Z ω)) at h2
  rw [← e, ← h2, hN, normal_map_mulVec _ _ Matrix.PosSemidef.one, Matrix.mulVec_zero,
    Matrix.mul_one, Matrix.transpose_transpose, hO]

end JepaIsotropy
