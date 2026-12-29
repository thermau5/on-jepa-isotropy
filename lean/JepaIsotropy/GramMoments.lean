import JepaIsotropy.InverseGram2
import JepaIsotropy.ValueExpansion

/-!
# Lemma C.2 in the form used by Lemma C.3

The moments of Lemma C.2 at `V = emb p d` give the structure `GramMoments`.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

/-- **Lemma C.2**, collected for the expansion of `r_n(T)`. -/
theorem exists_gramMoments {p d : ℕ} (_hd : 0 < d) (hdp : d < p) :
    ∃ C₁ C₂ n₀, 0 ≤ C₁ ∧ GramMoments p d C₁ C₂ n₀ := by
  obtain ⟨C₁, hC₁, h₁⟩ := integral_norm_inv_pow_bdd p 3
  obtain ⟨C₂, n₁, -, h₂⟩ := integral_second p d
  have hV := emb_orth hdp.le
  refine ⟨C₁, C₂, max n₁ (p + 7), hC₁, ?_⟩
  have hle : ∀ n ≥ max n₁ (p + 7), n₁ ≤ n ∧ p + 7 ≤ n := fun n hn => max_le_iff.1 hn
  refine ⟨lt_of_lt_of_le (by omega) (le_max_right _ _), fun n hn => ?_, fun n hn => ?_,
    fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩ <;>
    obtain ⟨hn₁, hn₂⟩ := hle n hn
  · exact ae_isUnit_gramOf (by omega)
  · exact integral_trace_inv (by omega)
  · exact integral_trace_inv_sub hV (by omega)
  · simpa only [pow_one] using (integral_norm_inv_pow_le (p := p) (n := n) le_rfl (by omega)).1
  · exact h₁ n (by omega)
  · simp only [sum_coef]
    exact h₂ n hn₁ _ hV

end JepaIsotropy
