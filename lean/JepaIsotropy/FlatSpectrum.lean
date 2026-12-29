import Mathlib

/-!
# Lemma C.4 (Appendix C.10): the flat spectrum is the unique minimizer when `λ_d ≥ α`

This file proves Step 3 of the lemma.  The input is the expansion proved in Steps 1 and 2,
`r_n(λ) = A_n + v² c_n ∑ λ_i⁻¹ + e_n(λ)` with `v = σ² / n` and Hessian bound `C n⁻³` on `e_n`.
The Hessian bound enters through its consequence that `e_n + (C n⁻³ / 2) ‖λ‖²` is convex.
-/

namespace JepaIsotropy

open Finset Filter Topology

variable {d : ℕ} {α τ : ℝ}

/-- The truncated simplex `{λ : λ_i ≥ α for all i, ∑ λ_i = τ}`. -/
def truncatedSimplex (d : ℕ) (α τ : ℝ) : Set (Fin d → ℝ) :=
  {l | (∀ i, α ≤ l i) ∧ ∑ i, l i = τ}

/-- The flat spectrum `(τ/d, …, τ/d)`. -/
noncomputable def flat (d : ℕ) (τ : ℝ) : Fin d → ℝ := fun _ => τ / d

lemma convex_truncatedSimplex : Convex ℝ (truncatedSimplex d α τ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (hx.1 i) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.1 i) hb
    have h3 : α = a * α + b * α := by rw [← add_mul, hab, one_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2]
    rw [← add_mul, hab, one_mul]

lemma le_trace_of_mem (hα : 0 < α) {l : Fin d → ℝ} (hl : l ∈ truncatedSimplex d α τ)
    (i : Fin d) : l i ≤ τ := by
  rw [← hl.2]
  exact Finset.single_le_sum (f := l) (fun j _ => hα.le.trans (hl.1 j)) (Finset.mem_univ i)

/-- On `(0, τ]` the function `x⁻¹` is strongly convex with modulus `2 / τ³`. -/
lemma inv_strong_convex {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (hxτ : x ≤ τ) (hyτ : y ≤ τ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y)⁻¹ - (a * x + b * y) ^ 2 / τ ^ 3 ≤
      a * (x⁻¹ - x ^ 2 / τ ^ 3) + b * (y⁻¹ - y ^ 2 / τ ^ 3) := by
  have hτ : 0 < τ := hx.trans_le hxτ
  have hb' : b = 1 - a := by linarith
  have hz : 0 < a * x + b * y := by
    rcases ha.eq_or_lt with h | h
    · have : b = 1 := by linarith
      simpa [← h, this] using hy
    · have := mul_pos h hx
      have := mul_nonneg hb hy.le
      linarith
  have hzτ : a * x + b * y ≤ τ := by nlinarith
  have key : a * x⁻¹ + b * y⁻¹ - (a * x + b * y)⁻¹ =
      a * b * (x - y) ^ 2 / (x * y * (a * x + b * y)) := by
    field_simp
    subst hb'
    ring
  have hden : x * y * (a * x + b * y) ≤ τ ^ 3 := by
    calc x * y * (a * x + b * y) ≤ τ * τ * τ := by gcongr
      _ = τ ^ 3 := by ring
  have hge : a * b * (x - y) ^ 2 / τ ^ 3 ≤
      a * b * (x - y) ^ 2 / (x * y * (a * x + b * y)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hsq : a * b * (x - y) ^ 2 / τ ^ 3 =
      a * (x ^ 2 / τ ^ 3) + b * (y ^ 2 / τ ^ 3) - (a * x + b * y) ^ 2 / τ ^ 3 := by
    subst hb'
    ring
  linarith

lemma convexOn_sum_inv (hα : 0 < α) :
    ConvexOn ℝ (truncatedSimplex d α τ)
      (fun l => ∑ i, (l i)⁻¹ - (∑ i, l i ^ 2) / τ ^ 3) := by
  refine ⟨convex_truncatedSimplex, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div,
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => inv_strong_convex (hα.trans_le (hx.1 i))
    (hα.trans_le (hy.1 i)) (le_trace_of_mem hα hx i) (le_trace_of_mem hα hy i) ha hb hab

lemma strictConvexOn_sum_sq :
    StrictConvexOn ℝ (truncatedSimplex d α τ) (fun l => ∑ i, l i ^ 2) := by
  refine ⟨convex_truncatedSimplex, fun x _ y _ hxy a b ha hb hab => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hxy
  have hb' : b = 1 - a := by linarith
  have h : ∀ i, a * x i ^ 2 + b * y i ^ 2 - (a * x i + b * y i) ^ 2 =
      a * b * (x i - y i) ^ 2 := fun i => by subst hb'; ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · have := h i
    have : 0 ≤ a * b * (x i - y i) ^ 2 := by positivity
    linarith [h i]
  · have : 0 < a * b * (x j - y j) ^ 2 := by
      have := sub_ne_zero.2 hj
      positivity
    linarith [h j]

/-- A symmetric strictly convex function on the truncated simplex has its unique minimum at
the flat spectrum. -/
theorem flat_lt_of_strictConvexOn {f : (Fin d → ℝ) → ℝ}
    (hf : StrictConvexOn ℝ (truncatedSimplex d α τ) f)
    (hsym : ∀ (π : Equiv.Perm (Fin d)) (l : Fin d → ℝ), f (l ∘ π) = f l)
    {l : Fin d → ℝ} (hl : l ∈ truncatedSimplex d α τ) (hne : l ≠ flat d τ) :
    f (flat d τ) < f l := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact absurd (Subsingleton.elim _ _) hne
  have : NeZero d := ⟨hd.ne'⟩
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  -- the flat spectrum is the average of the cyclic shifts of `l`
  let s : Fin d → Fin d → ℝ := fun k => l ∘ Equiv.addRight k
  have hmem : ∀ k ∈ (univ : Finset (Fin d)), s k ∈ truncatedSimplex d α τ := fun k _ =>
    ⟨fun i => hl.1 _, by
      rw [← hl.2]
      exact Equiv.sum_comp (Equiv.addRight k) l⟩
  have havg : ∑ k, (1 / d : ℝ) • s k = flat d τ := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, flat]
    have : ∑ k, s k i = τ := by
      rw [← hl.2]
      exact Equiv.sum_comp (Equiv.addLeft i) l
    rw [this]
    ring
  have hdiff : ∃ j ∈ (univ : Finset (Fin d)), ∃ k ∈ (univ : Finset (Fin d)), s j ≠ s k := by
    by_contra hcon
    push Not at hcon
    apply hne
    have hconst : ∀ k, s k = l := fun k => by
      rw [hcon k (mem_univ _) 0 (mem_univ _)]
      funext i
      simp [s]
    rw [← havg]
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel hd', one_smul]
  have hjen := hf.map_sum_lt (t := univ) (w := fun _ => (1 / d : ℝ)) (p := s)
    (fun _ _ => by positivity) (by simp [hd']) hmem hdiff
  rw [havg] at hjen
  have hval : ∀ k, f (s k) = f l := fun k => hsym _ l
  simpa [hval, hd', ← mul_assoc] using hjen

/-- **Appendix C.10, flat spectrum as the unique minimizer for `λ_d ≥ α`.**  Given the
expansion of `r_n` from Steps 1 and 2 of the proof, there is a finite `N` such that for every
`n ≥ N` the flat spectrum is the unique minimizer of `r_n` on the truncated simplex. -/
theorem flatSpectrum_unique_minimizer {σ C cinf : ℝ} (hα : 0 < α) (hτ : 0 < τ) (hσ : 0 < σ)
    (r e : ℕ → (Fin d → ℝ) → ℝ) (A c : ℕ → ℝ)
    (hc : Tendsto c atTop (𝓝 cinf)) (hcinf : 0 < cinf)
    (hsym : ∀ n (π : Equiv.Perm (Fin d)) (l : Fin d → ℝ), r n (l ∘ π) = r n l)
    (N₀ : ℕ)
    (hexp : ∀ n ≥ N₀, ∀ l ∈ truncatedSimplex d α τ,
      r n l = A n + (σ ^ 2 / n) ^ 2 * c n * ∑ i, (l i)⁻¹ + e n l)
    (hhess : ∀ n ≥ N₀, ConvexOn ℝ (truncatedSimplex d α τ)
      (fun l => e n l + C / n ^ 3 / 2 * ∑ i, l i ^ 2)) :
    ∃ N, ∀ n ≥ N, ∀ l ∈ truncatedSimplex d α τ, l ≠ flat d τ → r n (flat d τ) < r n l := by
  have h1 : ∀ᶠ n in atTop, cinf / 2 < c n := hc.eventually_const_lt (by linarith)
  have h2 : ∀ᶠ n : ℕ in atTop, C * τ ^ 3 / (σ ^ 4 * cinf) < n :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (h1.and (h2.and ((eventually_ge_atTop N₀).and (eventually_gt_atTop 0))))
  refine ⟨N, fun n hn l hl hne => ?_⟩
  obtain ⟨hcn, hnC, hn0, hnpos⟩ := hN n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hcpos : 0 < c n := by linarith
  set κ : ℝ := (σ ^ 2 / n) ^ 2 * c n with hκ
  have hκpos : 0 < κ := by positivity
  -- the curvature of the reciprocal sum dominates the remainder
  have hdom : 0 < κ / τ ^ 3 - C / n ^ 3 / 2 := by
    rw [div_lt_iff₀ (by positivity)] at hnC
    have h3 : C * τ ^ 3 < 2 * n * (σ ^ 4 * c n) := by
      have : n * (σ ^ 4 * cinf) < 2 * n * (σ ^ 4 * c n) := by
        have : (0 : ℝ) < n * σ ^ 4 := by positivity
        nlinarith
      linarith
    have h4 : κ / τ ^ 3 - C / n ^ 3 / 2 =
        (2 * n * (σ ^ 4 * c n) - C * τ ^ 3) / (2 * n ^ 3 * τ ^ 3) := by
      rw [hκ]
      field_simp
    rw [h4]
    exact div_pos (by linarith) (by positivity)
  have hstrict : StrictConvexOn ℝ (truncatedSimplex d α τ) (r n) := by
    have hA := ((convexOn_sum_inv (d := d) (τ := τ) hα).smul hκpos.le).add (hhess n hn0)
    have hB : StrictConvexOn ℝ (truncatedSimplex d α τ)
        (fun l => (κ / τ ^ 3 - C / n ^ 3 / 2) * ∑ i, l i ^ 2) := by
      refine ⟨convex_truncatedSimplex, fun x hx y hy hxy a b ha hb hab => ?_⟩
      have := mul_lt_mul_of_pos_left (strictConvexOn_sum_sq.2 hx hy hxy ha hb hab) hdom
      simp only [smul_eq_mul] at this ⊢
      linarith
    have hAB := (hA.add_strictConvexOn hB).add_const (A n)
    refine hAB.congr fun l hl => ?_
    simp only [Pi.add_apply, smul_eq_mul]
    rw [hexp n hn0 l hl, ← hκ]
    ring
  exact flat_lt_of_strictConvexOn hstrict (hsym n) hl hne

end JepaIsotropy
