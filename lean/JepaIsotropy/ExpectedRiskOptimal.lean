import JepaIsotropy.ValueExpansion

/-!
# Proposition 4.3 from Lemmas C.1 to C.5

The risk `r_n(T)` is `expRisk t T n (σ² / n)`, for any choice `t` of the best rank-`d`
approximation.  Its minimizers over `rank T ≤ d` and `Tr (Tᵀ T) = τ` are the targets with the flat
spectrum.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder

variable {m p d : ℕ}

/-- The spectrum of a target of rank at most `d` and trace `τ` is in `Spectra d τ`. -/
lemma spectrum_mem (hdp : d ≤ p) {T : Matrix (Fin m) (Fin p) ℝ} (hT : T.rank ≤ d) {τ : ℝ}
    (hτ : (gram T).trace = τ) : (fun i : Fin d => lam T i) ∈ Spectra d τ := by
  refine ⟨fun i => lam_nonneg T i, ?_⟩
  obtain ⟨V, hV⟩ := exists_isRightSVD T
  have h1 : (gram T).trace = ∑ j : Fin p, lam T j := by
    rw [hV.spec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV.orth, Matrix.one_mul,
      Matrix.trace_diagonal]
  have h2 : ∑ j : Fin p, lam T j = ∑ i ∈ Finset.range p, lam T i :=
    Fin.sum_univ_eq_sum_range (fun i => lam T i) p
  have h3 : ∑ i : Fin d, lam T i = ∑ i ∈ Finset.range d, lam T i :=
    Fin.sum_univ_eq_sum_range (fun i => lam T i) d
  rw [h3, ← hτ, h1, h2]
  refine Finset.sum_subset (Finset.range_mono hdp) fun i _ hi => ?_
  exact lam_eq_zero_of_rank_le hT (not_lt.1 fun h => hi (Finset.mem_range.2 h))

/-- **Proposition 4.3, second claim, from the inputs of the three regimes.** -/
theorem flat_optimal_of_inputs {C₁ C₂ C : ℝ} {n₀ : ℕ} (hG : GramMoments p d C₁ C₂ n₀)
    (hd : 0 < d) (hdm : d < m) (hdp : d < p) {t : Vec m p → Vec m p}
    (ht : ∀ x, IsBest (lowRank d) x (t x)) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hC : 0 ≤ C)
    (h : RegimeInputs d τ σ (d * ((m : ℝ) + p - d)) (((m : ℝ) - d) * (p - d))
      (fun n l => (expRisk t (diagT m p l) n (σ ^ 2 / n)).toReal)
      (meanA m p d σ) (meanC m p d) C n₀) :
    ∃ N, ∀ n ≥ N, ∀ T₀ T : Matrix (Fin m) (Fin p) ℝ, T₀.rank ≤ d → T.rank ≤ d →
      (gram T₀).trace = τ → (gram T).trace = τ → (∀ i < d, lam T₀ i = τ / d) →
      expRisk t T₀ n (σ ^ 2 / n) ≠ ⊤ ∧
      expRisk t T₀ n (σ ^ 2 / n) ≤ expRisk t T n (σ ^ 2 / n) ∧
      (expRisk t T n (σ ^ 2 / n) = expRisk t T₀ n (σ ^ 2 / n) ↔ ∀ i < d, lam T i = τ / d) := by
  have hq : (0 : ℝ) < ((m : ℝ) - d) * (p - d) :=
    mul_pos (sub_pos.2 (Nat.cast_lt.2 hdm)) (sub_pos.2 (Nat.cast_lt.2 hdp))
  obtain ⟨N, hN⟩ := one_threshold hd hτ hσ hq hC h
  refine ⟨max N n₀, fun n hn T₀ T h₀ hT ht₀ htT hflat => ?_⟩
  have hn1 : N ≤ n := (le_max_left _ _).trans hn
  have hn2 : n₀ ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by
    have := hG.pos
    exact_mod_cast (by omega : 0 < n)
  have hv : 0 < σ ^ 2 / (n : ℝ) := by positivity
  have e0 : (fun i : Fin d => lam T₀ i) = fun _ => τ / d := funext fun i => hflat i i.2
  have r0 := expRisk_spectrum hdm.le ht h₀ n hv
  have r1 := expRisk_spectrum hdm.le ht hT n hv
  rw [e0] at r0
  have f0 := expRisk_ne_top hG hdp.le ht hn2 h₀ hv
  have f1 := expRisk_ne_top hG hdp.le ht hn2 hT hv
  refine ⟨f0, ?_⟩
  by_cases hl : (fun i : Fin d => lam T i) = fun _ => τ / d
  · have e : expRisk t T n (σ ^ 2 / n) = expRisk t T₀ n (σ ^ 2 / n) := by rw [r1, r0, hl]
    exact ⟨e.ge, fun _ i hi => congrFun hl ⟨i, hi⟩, fun _ => e⟩
  · have h1 := hN n hn1 _ (spectrum_mem hdp.le hT htT) hl
    simp only [← r0, ← r1] at h1
    have h2 := (ENNReal.toReal_lt_toReal f0 f1).1 h1
    exact ⟨h2.le, fun e => absurd e h2.ne', fun e => absurd (funext fun i : Fin d => e (i : ℕ) i.2) hl⟩

end JepaIsotropy
