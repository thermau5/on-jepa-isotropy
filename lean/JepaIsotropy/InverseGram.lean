import JepaIsotropy.ExpectedRisk

/-!
# Lemma C.2: inverse moments of the sample Gram matrix

`Z` has independent `N(0, 1)` entries and `Q_n = Zᵀ Z / n`.  The diagonal entry `(Zᵀ Z)⁻¹_{ii}` is
`1 / ‖(I - P) z_i‖²`, with `P` the projection onto the span of the other columns.  Given these
columns, `(I - P) z_i` is standard Gaussian in dimension `n - p + 1`, so the inverse moments are
one-dimensional integrals.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder

variable {m p n : ℕ}

/-! ### Inverse moments of the norm of a Gaussian vector -/

/-- The radial Gaussian integral. -/
noncomputable def radial (q : ℕ) : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ), y ^ q * Real.exp (-(1 / 2) * y ^ 2)

lemma radial_eq (q : ℕ) :
    radial q = (1 / 2 : ℝ) ^ (-((q : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((q : ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (q : ℝ)) (b := 1 / 2) two_pos
    (by have : (0 : ℝ) ≤ q := Nat.cast_nonneg _
        linarith) (by norm_num)
  rw [← h, radial]
  simp only [Real.rpow_natCast, Real.rpow_two]

lemma radial_succ (q : ℕ) : radial (q + 2) = (q + 1) * radial q := by
  have hq : (0 : ℝ) < ((q : ℝ) + 1) / 2 := by positivity
  rw [radial_eq, radial_eq]
  have e1 : (((q + 2 : ℕ) : ℝ) + 1) / 2 = ((q : ℝ) + 1) / 2 + 1 := by push_cast; ring
  have e2 : -(((q + 2 : ℕ) : ℝ) + 1) / 2 = -((q : ℝ) + 1) / 2 + (-1) := by push_cast; ring
  rw [e1, e2, Real.Gamma_add_one hq.ne', Real.rpow_add (by norm_num), Real.rpow_neg_one]
  ring

lemma integrableOn_radial (q : ℕ) :
    IntegrableOn (fun y : ℝ => y ^ q * Real.exp (-(1 / 2) * y ^ 2)) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (q : ℝ))
    (by have : (0 : ℝ) ≤ q := Nat.cast_nonneg _
        linarith)
  simpa only [Real.rpow_natCast] using h

section inverse_norm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma stdGaussian_inv_norm_aux (w : ℕ) (hw : 2 * w < Module.finrank ℝ E) :
    Integrable (fun x : E => ((‖x‖ ^ 2)⁻¹) ^ w) (stdGaussian E) ∧
      ∫ x, ((‖x‖ ^ 2)⁻¹) ^ w ∂(stdGaussian E)
        = (Module.finrank ℝ E * (volume.real (Metric.ball (0 : E) 1) * gaussConst E))
          * radial (Module.finrank ℝ E - 1 - 2 * w) := by
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set k := Module.finrank ℝ E with hk
  set f : ℝ → ℝ := fun y => gaussConst E * Real.exp (-(1 / 2) * y ^ 2) * ((y ^ 2)⁻¹) ^ w with hf
  have hdm : Measurable fun x : E => ENNReal.ofReal (gaussDens x) :=
    continuous_gaussDens.measurable.ennreal_ofReal
  have hpt : ∀ y ∈ Set.Ioi (0 : ℝ), y ^ (k - 1) • f y
      = gaussConst E * (y ^ (k - 1 - 2 * w) * Real.exp (-(1 / 2) * y ^ 2)) := by
    intro y hy
    have hy0 : y ≠ 0 := (Set.mem_Ioi.1 hy).ne'
    have e : y ^ (k - 1) = y ^ (k - 1 - 2 * w) * (y ^ 2) ^ w := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    simp only [hf, smul_eq_mul, inv_pow]
    rw [e]
    field_simp
  have hint : Integrable (fun x : E => f ‖x‖) volume := by
    rw [integrable_fun_norm_addHaar (volume : Measure E), ← hk]
    have h1 : IntegrableOn (fun y : ℝ => gaussConst E
        * (y ^ (k - 1 - 2 * w) * Real.exp (-(1 / 2) * y ^ 2))) (Set.Ioi 0) :=
      (integrableOn_radial _).const_mul _
    exact h1.congr_fun (fun y hy => (hpt y hy).symm) measurableSet_Ioi
  have hval : ∫ x : E, f ‖x‖ = (k * (volume.real (Metric.ball (0 : E) 1) * gaussConst E))
      * radial (k - 1 - 2 * w) := by
    rw [integral_fun_norm_addHaar (volume : Measure E), ← hk,
      setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, ← radial, nsmul_eq_mul,
      smul_eq_mul]
    ring
  have e : ∀ x : E, (ENNReal.ofReal (gaussDens x)).toReal • ((‖x‖ ^ 2)⁻¹) ^ w = f ‖x‖ := by
    intro x
    rw [ENNReal.toReal_ofReal (gaussDens_pos x).le, smul_eq_mul, gaussDens]
  refine ⟨?_, ?_⟩
  · rw [stdGaussian_eq_withDensity, integrable_withDensity_iff_integrable_smul' hdm (by simp)]
    simpa only [e] using hint
  · rw [stdGaussian_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hdm (by simp)]
    simp only [e]
    exact hval

/-- `E ‖g‖^{-2w} = ∏_{j=1}^w 1 / (k - 2 j)` for `g` standard Gaussian in dimension `k > 2 w`. -/
theorem stdGaussian_inv_norm (w : ℕ) (hw : 2 * w < Module.finrank ℝ E) :
    Integrable (fun x : E => ((‖x‖ ^ 2)⁻¹) ^ w) (stdGaussian E) ∧
      ∫ x, ((‖x‖ ^ 2)⁻¹) ^ w ∂(stdGaussian E)
        = ∏ j ∈ Finset.range w, ((Module.finrank ℝ E : ℝ) - 2 * (j + 1))⁻¹ := by
  refine ⟨(stdGaussian_inv_norm_aux w hw).1, ?_⟩
  induction w with
  | zero => simp
  | succ w ih =>
    have h1 := ih (by omega)
    rw [Finset.prod_range_succ, ← h1, (stdGaussian_inv_norm_aux w (by omega)).2,
      (stdGaussian_inv_norm_aux (w + 1) hw).2]
    set k := Module.finrank ℝ E
    have e : k - 1 - 2 * w = (k - 1 - 2 * (w + 1)) + 2 := by omega
    have e2 : ((k - 1 - 2 * (w + 1) : ℕ) : ℝ) + 1 = (k : ℝ) - 2 * (w + 1) := by
      have : k = (k - 1 - 2 * (w + 1)) + 1 + 2 * (w + 1) := by omega
      have h := congrArg (Nat.cast (R := ℝ)) this
      push_cast at h
      linarith
    have hpos : (0 : ℝ) < (k : ℝ) - 2 * (w + 1) := by
      have : ((2 * (w + 1) : ℕ) : ℝ) < k := Nat.cast_lt.2 hw
      push_cast at this; linarith
    rw [e, radial_succ, e2]
    field_simp

/-- The same moments for the projection of a Gaussian vector onto a subspace. -/
lemma stdGaussian_inv_proj (K : Submodule ℝ E) (w : ℕ) (hw : 2 * w < Module.finrank ℝ K) :
    Integrable (fun x : E => ((‖K.orthogonalProjectionOnto x‖ ^ 2)⁻¹) ^ w) (stdGaussian E) ∧
      ∫ x, ((‖K.orthogonalProjectionOnto x‖ ^ 2)⁻¹) ^ w ∂(stdGaussian E)
        = ∏ j ∈ Finset.range w, ((Module.finrank ℝ K : ℝ) - 2 * (j + 1))⁻¹ := by
  have hmap : (stdGaussian E).map K.orthogonalProjectionOnto = stdGaussian K := by
    refine map_coisometry _ fun t => ?_
    rw [Submodule.adjoint_orthogonalProjectionOnto]
    rfl
  obtain ⟨h1, h2⟩ := stdGaussian_inv_norm (E := K) w hw
  have hm : Measurable (K.orthogonalProjectionOnto : E → K) :=
    K.orthogonalProjectionOnto.continuous.measurable
  have hfm : Measurable fun x : K => ((‖x‖ ^ 2)⁻¹) ^ w := by fun_prop
  rw [← hmap] at h1 h2
  exact ⟨(integrable_map_measure hfm.aestronglyMeasurable hm.aemeasurable).1 h1,
    by rw [← h2, integral_map hm.aemeasurable hfm.aestronglyMeasurable]⟩

end inverse_norm

/-! ### Diagonal entries of the inverse of a Gram matrix -/

section diag

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `(CᵀC)⁻¹_{ii} = 1 / ‖(I - P) c_i‖²`, with `P` the projection onto the span of the other
columns. -/
lemma inv_gram_diag {c : Fin (p + 1) → E} (hc : LinearIndependent ℝ c) (i : Fin (p + 1)) :
    (Matrix.gram ℝ c)⁻¹ i i = (‖(Submodule.span ℝ
      (Set.range fun j => c (i.succAbove j)))ᗮ.orthogonalProjectionOnto (c i)‖ ^ 2)⁻¹ := by
  set K := Submodule.span ℝ (Set.range fun j => c (i.succAbove j)) with hK
  set W := Matrix.gram ℝ c with hW
  have hdet : IsUnit W.det := isUnit_iff_ne_zero.2 (det_gram_ne_zero_iff_linearIndependent.2 hc)
  set u : E := ∑ j, W⁻¹ j i • c j with hu
  have hin : ∀ l, ⟪c l, u⟫ = (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) l i := by
    intro l
    rw [← Matrix.mul_nonsing_inv W hdet, Matrix.mul_apply, hu, inner_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right, hW, Matrix.gram_apply, mul_comm]
  have huK : u ∈ Kᗮ := by
    rw [hK, Submodule.mem_orthogonal]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      simp only
      rw [hin, Matrix.one_apply_ne (Fin.succAbove_ne i j)]
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  have hPu : Kᗮ.orthogonalProjectionOnto u = W⁻¹ i i • Kᗮ.orthogonalProjectionOnto (c i) := by
    rw [hu, map_sum, Fin.sum_univ_succAbove _ i, map_smul, add_eq_left]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero, smul_zero]
    exact Submodule.subset_span ⟨j, rfl⟩
  have h1 : (1 : ℝ) = W⁻¹ i i * ‖Kᗮ.orthogonalProjectionOnto (c i)‖ ^ 2 := by
    have h2 := hin i
    rw [Matrix.one_apply_eq] at h2
    have h3 : ⟪Kᗮ.orthogonalProjectionOnto (c i), (⟨u, huK⟩ : Kᗮ)⟫ = ⟪c i, u⟫ :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := Kᗮ) ⟨u, huK⟩ (c i)
    have h4 : Kᗮ.orthogonalProjectionOnto u = ⟨u, huK⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := Kᗮ) ⟨u, huK⟩
    rw [← h2]
    rw [← h3, ← h4, hPu, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hne : ‖Kᗮ.orthogonalProjectionOnto (c i)‖ ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact one_ne_zero h1
  exact eq_inv_of_mul_eq_one_left h1.symm

end diag

/-! ### Independent Gaussian columns -/

/-- Independent Gaussian columns are linearly independent almost surely. -/
lemma ae_linearIndependent (h : p ≤ n) : ∀ᵐ c ∂(rows p n), LinearIndependent ℝ c := by
  induction p with
  | zero => exact Eventually.of_forall fun c => linearIndependent_empty_type
  | succ p ih =>
    set μ := stdGaussian (EuclideanSpace ℝ (Fin n))
    have hms : MeasurableSet {c : Fin (p + 1) → EuclideanSpace ℝ (Fin n) |
        LinearIndependent ℝ c} := by
      simp only [← det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)]
      have hcont : Continuous fun c : Fin (p + 1) → EuclideanSpace ℝ (Fin n) =>
          (Matrix.gram ℝ c).det := by
        refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
        simp only [Matrix.gram_apply]
        fun_prop
      exact (measurableSet_singleton (0 : ℝ)).compl.preimage hcont.measurable
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (p + 1) => μ) 0
    have hmp' := hmp.symm
    have hmap := hmp'.map_eq
    rw [rows, ← hmap, ae_map_iff hmp'.measurable.aemeasurable hms]
    refine (Measure.ae_prod_iff_ae_ae (hmp'.measurable hms)).2 ?_
    refine (Measure.ae_ae_comm (hmp'.measurable hms)).2 ?_
    filter_upwards [ih (by omega)] with c hc
    set K := Submodule.span ℝ (Set.range c)
    have hK : K ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank ℝ K = p := by
        rw [finrank_span_eq_card hc, Fintype.card_fin]
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at h1
      omega
    have h0 : μ (K : Set (EuclideanSpace ℝ (Fin n))) = 0 :=
      stdGaussian_absolutelyContinuous (Measure.addHaar_submodule _ K hK)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
    have h2 : LinearIndependent ℝ (Fin.cons x c : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :=
      hc.finCons hx
    simpa [MeasurableEquiv.piFinSuccAbove, Fin.insertNth_zero'] using h2

lemma measurable_inv_gram (i j : Fin p) :
    Measurable fun c : Fin p → EuclideanSpace ℝ (Fin n) => (Matrix.gram ℝ c)⁻¹ i j := by
  have hg : Continuous fun c : Fin p → EuclideanSpace ℝ (Fin n) => Matrix.gram ℝ c := by
    refine continuous_matrix fun i j => ?_
    simp only [Matrix.gram_apply]
    fun_prop
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact hg.matrix_det.measurable.inv.mul (hg.matrix_adjugate.matrix_elem i j).measurable

lemma insertNth_same {E : Type*} [MeasurableSpace E] (i : Fin (p + 1)) (q : E × (Fin p → E)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ => E) i).symm q i = q.1 :=
  Fin.insertNth_apply_same (α := fun _ => E) i q.1 q.2

lemma insertNth_succAbove {E : Type*} [MeasurableSpace E] (i : Fin (p + 1)) (q : E × (Fin p → E))
    (j : Fin p) : (MeasurableEquiv.piFinSuccAbove (fun _ => E) i).symm q (i.succAbove j) = q.2 j :=
  Fin.insertNth_apply_succAbove (α := fun _ => E) i q.1 q.2 j

/-- The inverse moments of the diagonal entries of `(CᵀC)⁻¹`. -/
theorem inv_gram_moment (i : Fin p) (w : ℕ) (hw : p + 2 * w < n + 1) :
    Integrable (fun c => ((Matrix.gram ℝ c)⁻¹ i i) ^ w) (rows p n) ∧
      ∫ c, ((Matrix.gram ℝ c)⁻¹ i i) ^ w ∂(rows p n)
        = ∏ j ∈ Finset.range w, ((n : ℝ) - p - (2 * j + 1))⁻¹ := by
  obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := i.2; omega⟩
  set μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set A : ℝ := ∏ j ∈ Finset.range w, ((n : ℝ) - (p + 1 : ℕ) - (2 * j + 1))⁻¹ with hA
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (p + 1) => μ) i
  have hmp' := hmp.symm
  set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => EuclideanSpace ℝ (Fin n)) i).symm
    with he
  have he0 : ∀ q, e q i = q.1 := fun q => insertNth_same i q
  have he1 : ∀ q j, e q (i.succAbove j) = q.2 j := fun q j => insertNth_succAbove i q j
  set f : (Fin (p + 1) → EuclideanSpace ℝ (Fin n)) → ℝ := fun c => ((Matrix.gram ℝ c)⁻¹ i i) ^ w
    with hf
  have hfm : Measurable f := (measurable_inv_gram i i).pow_const w
  have hFm : Measurable (fun q => f (e q)) := hfm.comp e.measurable
  -- given the other columns
  have hli : ∀ᵐ c ∂(rows p n), ∀ᵐ x ∂μ, LinearIndependent ℝ (e (x, c)) := by
    have h1 := hmp'.quasiMeasurePreserving.ae (ae_linearIndependent (p := p + 1) (n := n) (by omega))
    have h2 := (Measure.measurePreserving_swap (μ := rows p n) (ν := μ)).quasiMeasurePreserving.ae h1
    exact Measure.ae_ae_of_ae_prod h2
  have hsec : ∀ᵐ c ∂(rows p n), Integrable (fun x => f (e (x, c))) μ ∧
      ∫ x, f (e (x, c)) ∂μ = A ∧ ∫ x, ‖f (e (x, c))‖ ∂μ = A := by
    filter_upwards [hli, ae_linearIndependent (p := p) (n := n) (by omega)] with c hc hc'
    set K := Submodule.span ℝ (Set.range c) with hK
    have hdim : Module.finrank ℝ Kᗮ = n - p := by
      have h1 := K.finrank_add_finrank_orthogonal
      rw [hK, finrank_span_eq_card hc', Fintype.card_fin, finrank_euclideanSpace_fin] at h1
      rw [hK]; omega
    have hae : (fun x => f (e (x, c)))
        =ᵐ[μ] fun x => ((‖Kᗮ.orthogonalProjectionOnto x‖ ^ 2)⁻¹) ^ w := by
      filter_upwards [hc] with x hx
      have h1 := inv_gram_diag hx i
      have h4 : (fun j => e (x, c) (i.succAbove j)) = c := funext fun j => he1 _ j
      rw [h4, he0] at h1
      simp only [hf]
      rw [h1]
    obtain ⟨h1, h2⟩ := stdGaussian_inv_proj Kᗮ w (by rw [hdim]; omega)
    have h3 : ∫ x, ((‖Kᗮ.orthogonalProjectionOnto x‖ ^ 2)⁻¹) ^ w ∂μ = A := by
      rw [h2, hA, hdim, Nat.cast_sub (by omega)]
      refine Finset.prod_congr rfl fun j _ => ?_
      push_cast
      ring_nf
    refine ⟨h1.congr hae.symm, by rw [integral_congr_ae hae, h3], ?_⟩
    rw [← h3]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx, Real.norm_of_nonneg (by positivity)]
  have hint : Integrable (fun q => f (e q)) (μ.prod (rows p n)) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    refine ⟨hsec.mono fun c h => h.1, ?_⟩
    exact (integrable_const A).congr (hsec.mono fun c h => h.2.2.symm)
  constructor
  · exact (hmp'.integrable_comp_emb e.measurableEmbedding).1 hint
  · have h1 := hmp'.integral_comp e.measurableEmbedding f
    rw [← rows] at h1
    change ∫ c, f c ∂(rows (p + 1) n) = A
    refine h1.symm.trans ?_
    refine (integral_prod_symm (fun q => f (e q)) hint).trans ?_
    rw [integral_congr_ae (hsec.mono fun c h => h.2.1)]
    simp

/-! ### Rows and columns -/

/-- The columns of the data matrix. -/
def dataCols (z : Fin n → EuclideanSpace ℝ (Fin p)) : Fin p → EuclideanSpace ℝ (Fin n) :=
  fun i => WithLp.toLp 2 fun k => z k i

lemma gramOf_eq_cols (z : Fin n → EuclideanSpace ℝ (Fin p)) :
    gramOf z = (n : ℝ)⁻¹ • Matrix.gram ℝ (dataCols z) := by
  ext i j
  rw [gramOf_apply, ← Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, Matrix.gram_apply,
    PiLp.inner_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by simp [dataCols, mul_comm]

lemma measurable_dataCols :
    Measurable (dataCols : (Fin n → EuclideanSpace ℝ (Fin p)) → Fin p → EuclideanSpace ℝ (Fin n)) := by
  have : Continuous
      (dataCols : (Fin n → EuclideanSpace ℝ (Fin p)) → Fin p → EuclideanSpace ℝ (Fin n)) := by
    unfold dataCols; fun_prop
  exact this.measurable

/-- The rows as one Gaussian vector. -/
def ofRows (x : Vec n p) : Fin n → EuclideanSpace ℝ (Fin p) :=
  fun k => WithLp.toLp 2 fun i => x (k, i)

lemma measurable_ofRows : Measurable (ofRows : Vec n p → Fin n → EuclideanSpace ℝ (Fin p)) := by
  have : Continuous (ofRows : Vec n p → Fin n → EuclideanSpace ℝ (Fin p)) := by
    unfold ofRows; fun_prop
  exact this.measurable

/-- `n` independent `N(0, I_p)` rows are one standard Gaussian vector of dimension `n p`. -/
lemma map_ofRows : (stdGaussian (Vec n p)).map ofRows = rows n p := by
  have hp : IsProbabilityMeasure ((stdGaussian (Vec n p)).map (ofRows (n := n) (p := p))) :=
    ⟨by rw [Measure.map_apply measurable_ofRows MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [rows, ← charFun_eq_pi_iff]
  intro t
  have hm : Measurable fun x : Vec n p => WithLp.toLp 2 (ofRows x) :=
    (WithLp.measurable_toLp 2 _).comp measurable_ofRows
  have e : ((stdGaussian (Vec n p)).map ofRows).map (WithLp.toLp 2)
      = (stdGaussian (Vec n p)).map fun x : Vec n p => WithLp.toLp 2 (ofRows x) :=
    Measure.map_map (WithLp.measurable_toLp 2 _) measurable_ofRows
  rw [e, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have h1 : ∀ x : Vec n p, ⟪WithLp.toLp 2 (ofRows x), t⟫
      = ⟪x, (WithLp.toLp 2 fun q => t q.1 q.2 : Vec n p)⟫ := by
    intro x
    simp only [PiLp.inner_apply, Fintype.sum_prod_type, ofRows]
  simp only [h1]
  rw [← charFun_apply, charFun_stdGaussian]
  simp only [charFun_stdGaussian, ← Complex.exp_sum]
  congr 1
  have h2 : ‖(WithLp.toLp 2 fun q => t q.1 q.2 : Vec n p)‖ ^ 2 = ∑ k, ‖t k‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  have h3 : ((‖(WithLp.toLp 2 fun q => t q.1 q.2 : Vec n p)‖ : ℂ)) ^ 2
      = ∑ k, (‖t k‖ : ℂ) ^ 2 := by exact_mod_cast h2
  rw [h3, ← Finset.sum_neg_distrib, Finset.sum_div]

/-- The columns of a Gaussian matrix are independent and standard Gaussian. -/
lemma map_cols : (rows n p).map dataCols = rows p n := by
  set L : Vec n p ≃ₗᵢ[ℝ] Vec p n :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodComm (Fin n) (Fin p)) with hL
  rw [← map_ofRows, ← map_ofRows, ← stdGaussian_map L,
    Measure.map_map measurable_dataCols measurable_ofRows,
    Measure.map_map measurable_ofRows L.continuous.measurable]
  rfl

/-- The row map `z ↦ z V`. -/
def mulRows {d : ℕ} (V : Matrix (Fin p) (Fin d) ℝ) (z : Fin n → EuclideanSpace ℝ (Fin p)) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  fun k => WithLp.toLp 2 fun j => ∑ i, z k i * V i j

lemma measurable_mulRows {d : ℕ} (V : Matrix (Fin p) (Fin d) ℝ) :
    Measurable (mulRows (n := n) V) := by
  have : Continuous (mulRows (n := n) V) := by unfold mulRows; fun_prop
  exact this.measurable

lemma gramOf_mulRows {d : ℕ} (V : Matrix (Fin p) (Fin d) ℝ)
    (z : Fin n → EuclideanSpace ℝ (Fin p)) : gramOf (mulRows V z) = Vᵀ * gramOf z * V := by
  have h : dataM (mulRows V z) = dataM z * V := by
    ext k j; simp [dataM, mulRows, Matrix.mul_apply]
  rw [gramOf, gramOf, gram, gram, h, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

/-- For `VᵀV = I_d`, the matrix `Z V` has `n` independent `N(0, I_d)` rows. -/
theorem map_mulRows {d : ℕ} {V : Matrix (Fin p) (Fin d) ℝ} (hV : Vᵀ * V = 1) :
    (rows n p).map (mulRows V) = rows n d := by
  have h : (stdGaussian (Vec n p)).map (lr (1 : Matrix (Fin n) (Fin n) ℝ) V)
      = stdGaussian (Vec n d) := by
    refine map_coisometry _ fun t => ?_
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [adjoint_lr, norm_sq_eq, norm_sq_eq, toM_lr, Matrix.transpose_one, Matrix.one_mul,
      ← frobSq_transpose, frobSq_eq_trace, ← frobSq_transpose, frobSq_eq_trace]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]
  rw [← map_ofRows, ← map_ofRows, ← h, Measure.map_map (measurable_mulRows V) measurable_ofRows,
    Measure.map_map measurable_ofRows (lr _ V).continuous.measurable]
  congr 1
  funext x k
  ext j
  have := congrFun (congrFun (toM_lr (1 : Matrix (Fin n) (Fin n) ℝ) V x) k) j
  rw [Matrix.one_mul, Matrix.mul_apply] at this
  exact this.symm

/-! ### Lemma C.2 -/

/-- **Lemma C.2, invertibility.** The sample Gram matrix is almost surely invertible for
`p ≤ n`. -/
theorem ae_isUnit_gramOf (h : p ≤ n) : ∀ᵐ z ∂(rows n p), IsUnit (gramOf z).det := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact Eventually.of_forall fun z => by simp
  have h1 := ae_linearIndependent h
  rw [← map_cols] at h1
  filter_upwards [ae_of_ae_map measurable_dataCols.aemeasurable h1] with z hz
  rw [gramOf_eq_cols, Matrix.det_smul, isUnit_iff_ne_zero]
  have hn : 0 < n := by omega
  exact mul_ne_zero (pow_ne_zero _ (by positivity)) (det_gram_ne_zero_iff_linearIndependent.2 hz)

lemma measurable_inv_gramOf (i j : Fin p) :
    Measurable fun z : Fin n → EuclideanSpace ℝ (Fin p) => (gramOf z)⁻¹ i j := by
  have hg := continuous_gramOf (n := n) (p := p)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact hg.matrix_det.measurable.inv.mul (hg.matrix_adjugate.matrix_elem i j).measurable

lemma measurable_inv_gramOf' :
    Measurable fun z : Fin n → EuclideanSpace ℝ (Fin p) => (gramOf z)⁻¹ :=
  Matrix.measurable_iff.2 measurable_inv_gramOf

/-- The moments of the diagonal entries of `Q_n⁻¹`. -/
theorem inv_gramOf_moment (i : Fin p) (w : ℕ) (hw : p + 2 * w < n + 1) :
    Integrable (fun z => ((gramOf z)⁻¹ i i) ^ w) (rows n p) ∧
      ∫ z, ((gramOf z)⁻¹ i i) ^ w ∂(rows n p)
        = (n : ℝ) ^ w * ∏ j ∈ Finset.range w, ((n : ℝ) - p - (2 * j + 1))⁻¹ := by
  have hn : 0 < n := by have := i.2; omega
  have hn' : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨h1, h2⟩ := inv_gram_moment (n := n) i w hw
  have hfm : Measurable fun c : Fin p → EuclideanSpace ℝ (Fin n) =>
      ((Matrix.gram ℝ c)⁻¹ i i) ^ w := (measurable_inv_gram i i).pow_const w
  rw [← map_cols] at h1 h2
  rw [integral_map measurable_dataCols.aemeasurable hfm.aestronglyMeasurable] at h2
  have h3 := (integrable_map_measure hfm.aestronglyMeasurable
    measurable_dataCols.aemeasurable).1 h1
  have hae : (fun z : Fin n → EuclideanSpace ℝ (Fin p) => ((gramOf z)⁻¹ i i) ^ w)
      =ᵐ[rows n p] fun z => (n : ℝ) ^ w * ((Matrix.gram ℝ (dataCols z))⁻¹ i i) ^ w := by
    filter_upwards [ae_isUnit_gramOf (p := p) (n := n) (by omega)] with z hz
    have hu : IsUnit (Matrix.gram ℝ (dataCols z)).det := by
      rw [gramOf_eq_cols, Matrix.det_smul] at hz
      exact isUnit_of_mul_isUnit_right hz
    have e : (gramOf z)⁻¹ = (n : ℝ) • (Matrix.gram ℝ (dataCols z))⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [gramOf_eq_cols, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hn',
        one_smul, Matrix.mul_nonsing_inv _ hu]
    rw [e, Matrix.smul_apply, smul_eq_mul, mul_pow]
  refine ⟨(h3.const_mul _).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_const_mul, h2]

/-- **Lemma C.2, first moment.** `E tr Q_n⁻¹ = n p / (n - p - 1)`. -/
theorem integral_trace_inv (h : p + 1 < n) :
    Integrable (fun z => ((gramOf z)⁻¹).trace) (rows n p) ∧
      ∫ z, ((gramOf z)⁻¹).trace ∂(rows n p) = (n : ℝ) * p / (n - p - 1) := by
  have h1 := fun i : Fin p => inv_gramOf_moment (n := n) i 1 (by omega)
  simp only [pow_one, Finset.prod_range_one] at h1
  simp only [Matrix.trace, Matrix.diag_apply]
  refine ⟨integrable_finsetSum _ fun i _ => (h1 i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (h1 i).1, Finset.sum_congr rfl fun i _ => (h1 i).2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [mul_zero, zero_add]
  ring

/-- **Lemma C.2, first moment of a compression.** `E tr (Vᵀ Q_n V)⁻¹ = n d / (n - d - 1)` for `V`
with orthonormal columns. -/
theorem integral_trace_inv_sub {d : ℕ} {V : Matrix (Fin p) (Fin d) ℝ} (hV : Vᵀ * V = 1)
    (h : d + 1 < n) :
    Integrable (fun z => ((Vᵀ * gramOf z * V)⁻¹).trace) (rows n p) ∧
      ∫ z, ((Vᵀ * gramOf z * V)⁻¹).trace ∂(rows n p) = (n : ℝ) * d / (n - d - 1) := by
  obtain ⟨h1, h2⟩ := integral_trace_inv (n := n) h
  have hfm : Measurable fun z : Fin n → EuclideanSpace ℝ (Fin d) => ((gramOf z)⁻¹).trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.measurable_fun_sum _ fun i _ => measurable_inv_gramOf i i
  rw [← map_mulRows hV] at h1 h2
  simp only [← gramOf_mulRows]
  exact ⟨(integrable_map_measure hfm.aestronglyMeasurable (measurable_mulRows V).aemeasurable).1 h1,
    by rw [← h2, integral_map (measurable_mulRows V).aemeasurable hfm.aestronglyMeasurable]⟩

lemma norm_le_trace {A : Matrix (Fin p) (Fin p) ℝ} (hA : 0 ≤ A) : ‖A‖ ≤ A.trace := by
  rw [← norm_root_sq hA]
  refine (opNorm_sq_le_frobSq _).trans (le_of_eq ?_)
  rw [frobSq_eq_trace, root_symm, root_mul hA]

lemma inv_gramOf_nonneg (z : Fin n → EuclideanSpace ℝ (Fin p)) : 0 ≤ (gramOf z)⁻¹ :=
  (gramOf_nonneg z).posSemidef.inv.nonneg

lemma norm_inv_pow_le (z : Fin n → EuclideanSpace ℝ (Fin p)) (w : ℕ) :
    ‖(gramOf z)⁻¹‖ ^ (w + 1) ≤ (p : ℝ) ^ w * ∑ i, ((gramOf z)⁻¹ i i) ^ (w + 1) := by
  have h0 : ∀ i ∈ Finset.univ, 0 ≤ (gramOf z)⁻¹ i i := fun i _ =>
    (inv_gramOf_nonneg z).posSemidef.diag_nonneg
  have h1 := pow_sum_le_card_mul_sum_pow h0 w
  rw [Finset.card_univ, Fintype.card_fin] at h1
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_trace (inv_gramOf_nonneg z)) _).trans h1

/-- **Lemma C.2, inverse moments of the operator norm.** -/
theorem integral_norm_inv_pow_le {w : ℕ} (hw : 1 ≤ w) (h : p + 2 * w - 1 < n) :
    Integrable (fun z => ‖(gramOf z)⁻¹‖ ^ w) (rows n p) ∧
      ∫ z, ‖(gramOf z)⁻¹‖ ^ w ∂(rows n p)
        ≤ (n : ℝ) ^ w * p ^ w / ∏ j ∈ Finset.Icc 1 w, ((n : ℝ) - p - (2 * j - 1)) := by
  obtain ⟨w, rfl⟩ : ∃ q, w = q + 1 := ⟨w - 1, by omega⟩
  have h1 := fun i : Fin p => inv_gramOf_moment (n := n) i (w + 1) (by omega)
  have hs : Integrable (fun z : Fin n → EuclideanSpace ℝ (Fin p) =>
      (p : ℝ) ^ w * ∑ i, ((gramOf z)⁻¹ i i) ^ (w + 1)) (rows n p) :=
    (integrable_finsetSum _ fun i _ => (h1 i).1).const_mul _
  have hi : Integrable (fun z => ‖(gramOf z)⁻¹‖ ^ (w + 1)) (rows n p) := by
    refine hs.mono' (((continuous_norm.measurable.comp measurable_inv_gramOf').pow_const
      _).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact norm_inv_pow_le z w
  refine ⟨hi, (integral_mono hi hs fun z => norm_inv_pow_le z w).trans (le_of_eq ?_)⟩
  have e : ∏ j ∈ Finset.Icc 1 (w + 1), ((n : ℝ) - p - (2 * j - 1))
      = ∏ j ∈ Finset.range (w + 1), ((n : ℝ) - p - (2 * j + 1)) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [integral_const_mul, integral_finsetSum _ fun i _ => (h1 i).1,
    Finset.sum_congr rfl fun i _ => (h1 i).2, e, Finset.prod_inv_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The inverse moments of the operator norm are bounded for `n ≥ p + 2 w + 1`. -/
theorem integral_norm_inv_pow_bdd (p w : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ p + 2 * w + 1,
    Integrable (fun z => ‖(gramOf z)⁻¹‖ ^ w) (rows n p) ∧
      ∫ z, ‖(gramOf z)⁻¹‖ ^ w ∂(rows n p) ≤ C := by
  refine ⟨((p : ℝ) * (p + 2 * w)) ^ w, by positivity, fun n hn => ?_⟩
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  obtain ⟨h1, h2⟩ := integral_norm_inv_pow_le (p := p) (n := n) hw (by omega)
  refine ⟨h1, h2.trans ?_⟩
  have hn' : (p : ℝ) + 2 * w + 1 ≤ n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hj : ∀ j ∈ Finset.Icc 1 w, (n : ℝ) / (p + 2 * w) ≤ (n : ℝ) - p - (2 * j - 1) := by
    intro j hj
    have hjw : (j : ℝ) ≤ w := by exact_mod_cast (Finset.mem_Icc.1 hj).2
    have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hnp : (0 : ℝ) < n := by linarith
  have h3 : ((n : ℝ) / (p + 2 * w)) ^ w
      ≤ ∏ j ∈ Finset.Icc 1 w, ((n : ℝ) - p - (2 * j - 1)) := by
    have h4 := Finset.prod_le_prod₀ (s := Finset.Icc 1 w)
      (f := fun _ => (n : ℝ) / (p + 2 * w)) (fun _ _ => by positivity) hj
    rwa [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel] at h4
  refine (div_le_div_of_nonneg_left (by positivity)
    (pow_pos (div_pos hnp (by linarith)) _) h3).trans (le_of_eq ?_)
  rw [div_pow, mul_pow]
  field_simp

end JepaIsotropy
