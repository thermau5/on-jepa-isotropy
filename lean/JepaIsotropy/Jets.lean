import JepaIsotropy.Expansion

/-!
# Expansion of the truncation error to every order

`truncation_jets` expands `[M + H]_d - M` to any order `k` into terms homogeneous in `H`, with
error `C κ^k ‖H‖^{k+1}`.  The exact identities of `Expansion.lean` express the error after the
quadratic term by products of lower-order quantities, so one substitution raises the order by one.
The terms are polynomials in `H`, stated here along lines (`truncation_jets_poly`).
-/

namespace JepaIsotropy

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {m p d a b c : ℕ}

/-- A matrix `M` with its pseudoinverse and projections. -/
structure Base (m p : ℕ) where
  M : Matrix (Fin m) (Fin p) ℝ
  Md : Matrix (Fin p) (Fin m) ℝ
  Pu : Matrix (Fin m) (Fin m) ℝ
  Pv : Matrix (Fin p) (Fin p) ℝ

def Base.Ok (d : ℕ) (θ : Base m p) : Prop := PInv d θ.M θ.Md θ.Pu θ.Pv 1

/-- `E` is a truncation of `M + H` for a small `H`, at scale `κ = 1`. -/
structure Adm (d : ℕ) (θ : Base m p) (H E : Matrix (Fin m) (Fin p) ℝ) : Prop where
  ok : θ.Ok d
  tr : Trunc d θ.M E H
  small : fn H ≤ 1 / 4

abbrev Fam (m p a b : ℕ) := Base m p → Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ →
  Matrix (Fin a) (Fin b) ℝ

lemma fn_mul_le (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ) :
    fn (A * B) ≤ fn A * fn B :=
  (fn_mul_right A B).trans (mul_le_mul_of_nonneg_left (opNorm_le_fn B) (fn_nonneg A))

lemma fn_zero : fn (0 : Matrix (Fin a) (Fin b) ℝ) = 0 := by
  have h := fn_sq (0 : Matrix (Fin a) (Fin b) ℝ)
  simpa [frobSq] using h

lemma fn_smul (r : ℝ) (A : Matrix (Fin a) (Fin b) ℝ) : fn (r • A) = |r| * fn A :=
  (norm_smul r (ofM A)).trans (by rw [Real.norm_eq_abs]; rfl)

lemma fn_neg (A : Matrix (Fin a) (Fin b) ℝ) : fn (-A) = fn A := norm_neg (ofM A)

lemma fn_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin a) (Fin b) ℝ) :
    fn (∑ i ∈ s, f i) ≤ ∑ i ∈ s, fn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fn_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (fn_add_le _ _).trans (by linarith)

/-! ### Error terms -/

def BigO (d k : ℕ) (X : Fam m p a b) : Prop :=
  ∃ C ≥ 0, ∀ θ H E, Adm d θ H E → fn (X θ H E) ≤ C * fn H ^ k

namespace BigO

variable {X Y : Fam m p a b} {k l : ℕ}

lemma mono (h : BigO d k X) (hl : l ≤ k) : BigO d l X := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun θ H E hA => (h θ H E hA).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  exact pow_le_pow_of_le_one (fn_nonneg _) (hA.small.trans (by norm_num)) hl

lemma congr (h : BigO d k X) (he : ∀ θ H E, Adm d θ H E → X θ H E = Y θ H E) : BigO d k Y := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun θ H E hA => he θ H E hA ▸ h θ H E hA⟩

lemma add (hX : BigO d k X) (hY : BigO d k Y) :
    BigO d k (fun θ H E => X θ H E + Y θ H E) := by
  obtain ⟨C, hC, h⟩ := hX
  obtain ⟨D, hD, h'⟩ := hY
  refine ⟨C + D, by positivity, fun θ H E hA => (fn_add_le _ _).trans ?_⟩
  linarith [h θ H E hA, h' θ H E hA]

lemma mul {Z : Fam m p b c} (hX : BigO d k X) (hZ : BigO d l Z) :
    BigO d (k + l) (fun θ H E => X θ H E * Z θ H E) := by
  obtain ⟨C, hC, h⟩ := hX
  obtain ⟨D, hD, h'⟩ := hZ
  refine ⟨C * D, by positivity, fun θ H E hA => (fn_mul_le _ _).trans ?_⟩
  have h1 := mul_le_mul (h θ H E hA) (h' θ H E hA) (fn_nonneg _)
    (mul_nonneg hC (pow_nonneg (fn_nonneg H) _))
  refine h1.trans (le_of_eq ?_)
  rw [pow_add]; ring

lemma sum {ι : Type*} (s : Finset ι) (f : ι → Fam m p a b) (h : ∀ i ∈ s, BigO d k (f i)) :
    BigO d k (fun θ H E => ∑ i ∈ s, f i θ H E) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun θ H E _ => by simp [fn_zero]⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end BigO

/-! ### Homogeneous terms -/

/-- `J` is homogeneous of degree `j`, a polynomial of degree at most `j` along every line, and
bounded by `C ‖H‖^j` with `C` independent of the base point. -/
structure Homog (d j : ℕ) (J : Base m p → Matrix (Fin m) (Fin p) ℝ → Matrix (Fin a) (Fin b) ℝ) :
    Prop where
  cont : ∀ θ, Continuous (J θ)
  hom : ∀ θ (r : ℝ) H, J θ (r • H) = r ^ j • J θ H
  poly : ∀ θ H D x y, ∃ q : Polynomial ℝ, q.natDegree ≤ j ∧ ∀ s : ℝ, J θ (H + s • D) x y = q.eval s
  bd : ∃ C ≥ 0, ∀ θ : Base m p, θ.Ok d → ∀ H, fn (J θ H) ≤ C * fn H ^ j

namespace Homog

variable {J L : Base m p → Matrix (Fin m) (Fin p) ℝ → Matrix (Fin a) (Fin b) ℝ} {i j k : ℕ}

lemma bigO (h : Homog d j J) : BigO d j (fun θ H _ => J θ H) := by
  obtain ⟨C, hC, h⟩ := h.bd
  exact ⟨C, hC, fun θ H E hA => h θ hA.ok H⟩

lemma zero : Homog d j (0 : Base m p → Matrix (Fin m) (Fin p) ℝ → Matrix (Fin a) (Fin b) ℝ) where
  cont _ := continuous_const
  hom _ _ _ := by simp
  poly _ _ _ _ _ := ⟨0, by simp, fun s => by simp⟩
  bd := ⟨0, le_rfl, fun θ _ H => by simp [fn_zero]⟩

lemma add (hJ : Homog d j J) (hL : Homog d j L) : Homog d j (J + L) where
  cont θ := (hJ.cont θ).add (hL.cont θ)
  hom θ r H := by simp only [Pi.add_apply, hJ.hom, hL.hom, smul_add]
  poly θ H D x y := by
    obtain ⟨q, hq, h⟩ := hJ.poly θ H D x y
    obtain ⟨q', hq', h'⟩ := hL.poly θ H D x y
    refine ⟨q + q', (Polynomial.natDegree_add_le _ _).trans (max_le hq hq'), fun s => ?_⟩
    rw [Polynomial.eval_add, ← h, ← h']; rfl
  bd := by
    obtain ⟨C, hC, h⟩ := hJ.bd
    obtain ⟨C', hC', h'⟩ := hL.bd
    refine ⟨C + C', by positivity, fun θ hθ H => (fn_add_le _ _).trans ?_⟩
    linarith [h θ hθ H, h' θ hθ H]

lemma sum {ι : Type*} (s : Finset ι)
    (f : ι → Base m p → Matrix (Fin m) (Fin p) ℝ → Matrix (Fin a) (Fin b) ℝ)
    (h : ∀ i ∈ s, Homog d j (f i)) : Homog d j (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma mul {K : Base m p → Matrix (Fin m) (Fin p) ℝ → Matrix (Fin b) (Fin c) ℝ}
    (hJ : Homog d i J) (hK : Homog d j K) : Homog d (i + j) (fun θ H => J θ H * K θ H) where
  cont θ := (hJ.cont θ).matrix_mul (hK.cont θ)
  hom θ r H := by
    simp only [hJ.hom, hK.hom, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add]
    rw [mul_comm]
  poly θ H D x y := by
    choose q hq h using fun z => hJ.poly θ H D x z
    choose q' hq' h' using fun z => hK.poly θ H D z y
    refine ⟨∑ z, q z * q' z, Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ =>
      Polynomial.natDegree_mul_le.trans (add_le_add (hq z) (hq' z)), fun s => ?_⟩
    rw [Matrix.mul_apply, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun z _ => by rw [Polynomial.eval_mul, ← h, ← h']
  bd := by
    obtain ⟨C, hC, h⟩ := hJ.bd
    obtain ⟨C', hC', h'⟩ := hK.bd
    refine ⟨C * C', by positivity, fun θ hθ H => (fn_mul_le _ _).trans ?_⟩
    refine (mul_le_mul (h θ hθ H) (h' θ hθ H) (fn_nonneg _)
      (mul_nonneg hC (pow_nonneg (fn_nonneg H) _))).trans (le_of_eq ?_)
    rw [pow_add]; ring

lemma transpose (hJ : Homog d j J) : Homog d j (fun θ H => (J θ H)ᵀ) where
  cont θ := (hJ.cont θ).matrix_transpose
  hom θ r H := by simp only [hJ.hom, Matrix.transpose_smul]
  poly θ H D x y := hJ.poly θ H D y x
  bd := by
    obtain ⟨C, hC, h⟩ := hJ.bd
    exact ⟨C, hC, fun θ hθ H => by rw [fn_transpose]; exact h θ hθ H⟩

lemma const (A : Base m p → Matrix (Fin a) (Fin b) ℝ)
    (h : ∃ C ≥ 0, ∀ θ : Base m p, θ.Ok d → fn (A θ) ≤ C) : Homog d 0 (fun θ _ => A θ) where
  cont _ := continuous_const
  hom _ _ _ := by simp
  poly θ _ _ x y := ⟨Polynomial.C (A θ x y), by simp, fun s => by simp⟩
  bd := by
    obtain ⟨C, hC, h⟩ := h
    exact ⟨C, hC, fun θ hθ H => by simpa using h θ hθ⟩

lemma ident : Homog d 1 (fun (_ : Base m p) H => H) where
  cont _ := continuous_id
  hom _ _ _ := by simp
  poly _ H D x y := ⟨Polynomial.C (H x y) + Polynomial.C (D x y) * Polynomial.X, by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le, fun s => by
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
          Polynomial.eval_X, mul_comm]; rfl⟩
  bd := ⟨1, zero_le_one, fun _ _ H => by simp⟩

end Homog

/-! ### Expansions -/

/-- `X` has an expansion into homogeneous terms of degrees `i, …, k - 1` with error
`O(‖H‖^k)`. -/
def Ex (d i k : ℕ) (X : Fam m p a b) : Prop :=
  ∃ J : ℕ → Base m p → Matrix (Fin m) (Fin p) ℝ → Matrix (Fin a) (Fin b) ℝ,
    (∀ j, Homog d j (J j)) ∧ (∀ j < i, J j = 0) ∧
    BigO d k (fun θ H E => X θ H E - ∑ j ∈ Finset.range k, J j θ H)

namespace Ex

variable {X Y : Fam m p a b} {i i' j k k' : ℕ}

lemma congr (h : Ex d i k X) (he : ∀ θ H E, Adm d θ H E → X θ H E = Y θ H E) : Ex d i k Y := by
  obtain ⟨J, h1, h2, h3⟩ := h
  exact ⟨J, h1, h2, h3.congr fun θ H E hA => by rw [he θ H E hA]⟩

lemma mono (h : Ex d i k X) (hi : i' ≤ i) (hk : k' ≤ k) : Ex d i' k' X := by
  obtain ⟨J, h1, h2, h3⟩ := h
  refine ⟨J, h1, fun j hj => h2 j (hj.trans_le hi), ?_⟩
  have h4 : BigO d k' (fun θ H (_ : Matrix (Fin m) (Fin p) ℝ) =>
      ∑ j ∈ Finset.Ico k' k, J j θ H) :=
    BigO.sum _ (fun j θ H _ => J j θ H) fun j hj => (h1 j).bigO.mono (Finset.mem_Ico.1 hj).1
  refine ((h3.mono hk).add h4).congr fun θ H E _ => ?_
  rw [← Finset.sum_range_add_sum_Ico _ hk]; abel

lemma add (hX : Ex d i k X) (hY : Ex d i k Y) : Ex d i k (fun θ H E => X θ H E + Y θ H E) := by
  obtain ⟨J, h1, h2, h3⟩ := hX
  obtain ⟨L, h1', h2', h3'⟩ := hY
  refine ⟨fun j => J j + L j, fun j => (h1 j).add (h1' j), fun j hj => by
    simp [h2 j hj, h2' j hj], ?_⟩
  refine (h3.add h3').congr fun θ H E _ => ?_
  simp only [Pi.add_apply, Finset.sum_add_distrib]; abel

lemma of_homog {J : Base m p → Matrix (Fin m) (Fin p) ℝ → Matrix (Fin a) (Fin b) ℝ}
    (hJ : Homog d j J) (k : ℕ) : Ex d j k (fun θ H _ => J θ H) := by
  refine ⟨fun l => if l = j then J else 0, fun l => ?_, fun l hl => ?_, ?_⟩
  · by_cases h : l = j
    · subst h; simpa using hJ
    · simpa [h] using Homog.zero
  · simp [hl.ne]
  · by_cases hk : j < k
    · refine ⟨0, le_rfl, fun θ H E _ => ?_⟩
      beta_reduce
      have : ∑ l ∈ Finset.range k, (if l = j then J else 0) θ H = J θ H := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_range.2 hk) h
      rw [this, sub_self, fn_zero]; simp
    · obtain ⟨C, hC, h⟩ := hJ.bigO.mono (not_lt.1 hk)
      refine ⟨C, hC, fun θ H E hA => ?_⟩
      beta_reduce
      have : ∑ l ∈ Finset.range k, (if l = j then J else 0) θ H = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        have : l ≠ j := by have := Finset.mem_range.1 hl; omega
        simp [this]
      rw [this, sub_zero]
      exact h θ H E hA

lemma of_bigO (h : BigO d k X) : Ex d k k X := by
  refine ⟨fun _ => 0, fun _ => Homog.zero, fun _ _ => rfl, ?_⟩
  simpa using h

lemma transpose (h : Ex d i k X) : Ex d i k (fun θ H E => (X θ H E)ᵀ) := by
  obtain ⟨J, h1, h2, C, hC, h3⟩ := h
  refine ⟨fun j θ H => (J j θ H)ᵀ, fun j => (h1 j).transpose, fun j hj => by
    funext θ H; simp [h2 j hj], C, hC, fun θ H E hA => ?_⟩
  beta_reduce
  rw [← Matrix.transpose_sum, ← Matrix.transpose_sub, fn_transpose]
  exact h3 θ H E hA

lemma poly_bigO (J : ℕ → Base m p → Matrix (Fin m) (Fin p) ℝ → Matrix (Fin a) (Fin b) ℝ)
    (h1 : ∀ j, Homog d j (J j)) (h2 : ∀ j < i, J j = 0) :
    BigO d i (fun θ H _ => ∑ j ∈ Finset.range k, J j θ H) := by
  refine BigO.sum _ (fun j θ H _ => J j θ H) fun j _ => ?_
  by_cases hj : j < i
  · refine ⟨0, le_rfl, fun θ H E _ => ?_⟩
    simp [h2 j hj, fn_zero]
  · exact (h1 j).bigO.mono (not_lt.1 hj)

lemma bigO (h : Ex d i k X) (hik : i ≤ k) : BigO d i X := by
  obtain ⟨J, h1, h2, h3⟩ := h
  exact ((h3.mono hik).add (poly_bigO (k := k) J h1 h2)).congr fun θ H E _ => sub_add_cancel _ _

lemma prod_identity (u : ℕ → Matrix (Fin a) (Fin b) ℝ) (w : ℕ → Matrix (Fin b) (Fin c) ℝ)
    (U : Matrix (Fin a) (Fin b) ℝ) (W : Matrix (Fin b) (Fin c) ℝ) (k l n : ℕ) :
    (∑ x ∈ Finset.range k, u x) * (W - ∑ y ∈ Finset.range l, w y)
      + (U - ∑ x ∈ Finset.range k, u x) * W
      + ∑ q ∈ Finset.range k ×ˢ Finset.range l with ¬ q.1 + q.2 < n, u q.1 * w q.2
    = U * W - ∑ r ∈ Finset.range n,
        ∑ q ∈ Finset.range k ×ˢ Finset.range l with q.1 + q.2 = r, u q.1 * w q.2 := by
  set S := Finset.range k ×ˢ Finset.range l with hS
  have e1 : ∑ r ∈ Finset.range n, ∑ q ∈ S with q.1 + q.2 = r, u q.1 * w q.2
      = ∑ q ∈ S with q.1 + q.2 < n, u q.1 * w q.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := S.filter fun q => q.1 + q.2 < n)
      (t := Finset.range n) (g := fun q => q.1 + q.2)
      (fun q hq => Finset.mem_range.2 (Finset.mem_filter.1 hq).2)]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.filter_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    have := Finset.mem_range.1 hr
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, h2⟩
    · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
  have e2 : (∑ x ∈ Finset.range k, u x) * (∑ y ∈ Finset.range l, w y)
      = ∑ q ∈ S, u q.1 * w q.2 := by
    rw [Matrix.sum_mul, hS, Finset.sum_product]
    exact Finset.sum_congr rfl fun x _ => Matrix.mul_sum _ _ _
  have e3 := Finset.sum_filter_add_sum_filter_not S (fun q : ℕ × ℕ => q.1 + q.2 < n)
    (fun q => u q.1 * w q.2)
  rw [e1, Matrix.mul_sub, Matrix.sub_mul, e2, ← e3]
  abel

lemma mul {Z : Fam m p b c} {i j k l n : ℕ} (hX : Ex d i k X) (hZ : Ex d j l Z)
    (h1 : n ≤ i + l) (h2 : n ≤ k + j) (hjl : j ≤ l) :
    Ex d (i + j) n (fun θ H E => X θ H E * Z θ H E) := by
  have hZO := hZ.bigO hjl
  obtain ⟨J, a1, a2, a3⟩ := hX
  obtain ⟨L, b1, b2, b3⟩ := hZ
  have hterm : ∀ q : ℕ × ℕ, Homog d (q.1 + q.2) (fun θ H => J q.1 θ H * L q.2 θ H) :=
    fun q => (a1 q.1).mul (b1 q.2)
  refine ⟨fun r => ∑ q ∈ Finset.range k ×ˢ Finset.range l with q.1 + q.2 = r,
    fun θ H => J q.1 θ H * L q.2 θ H, fun r => Homog.sum _ _ fun q hq => ?_, fun r hr => ?_, ?_⟩
  · have := (Finset.mem_filter.1 hq).2
    subst this
    exact hterm q
  · refine Finset.sum_eq_zero fun q hq => ?_
    have := (Finset.mem_filter.1 hq).2
    funext θ H
    by_cases h : q.1 < i
    · simp [a2 _ h]
    · simp [b2 q.2 (by omega)]
  · have t1 := (poly_bigO (k := k) J a1 a2).mul b3
    have t2 := a3.mul hZO
    have t3 : BigO d n (fun θ H (_ : Matrix (Fin m) (Fin p) ℝ) =>
        ∑ q ∈ Finset.range k ×ˢ Finset.range l with ¬ q.1 + q.2 < n,
          J q.1 θ H * L q.2 θ H) := by
      let f : ℕ × ℕ → Fam m p a c := fun q θ H _ => J q.1 θ H * L q.2 θ H
      have hf : ∀ q : ℕ × ℕ, BigO d (q.1 + q.2) (f q) := fun q => (hterm q).bigO
      exact BigO.sum _ f fun q hq => (hf q).mono (not_lt.1 (Finset.mem_filter.1 hq).2)
    refine (((t1.mono h1).add (t2.mono h2)).add t3).congr fun θ H E _ => ?_
    simp only [Finset.sum_apply]
    exact prod_identity (fun x => J x θ H) (fun y => L y θ H) _ _ k l n

end Ex

/-! ### The error after the quadratic term -/

def famF : Fam m p m p := fun θ _ E => E - θ.M
def famN : Fam m p m p := fun θ H E => θ.M + H - E
def jT : Base m p → Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ :=
  fun θ H => tang θ.Pu θ.Pv H
def jQ : Base m p → Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ :=
  fun θ H => quad θ.Md θ.Pu θ.Pv H
def famR : Fam m p m p := fun θ H E => E - θ.M - jT θ H
def famS : Fam m p m p := fun θ H E => E - θ.M - jT θ H - jQ θ H
noncomputable def famB : Fam m p p p := fun θ _ E => (1 + θ.Md * (E - θ.M))⁻¹

lemma fn_le_of_norm {n : ℕ} (A : Matrix (Fin n) (Fin a) ℝ) (h : ‖A‖ ≤ 1) :
    fn A ≤ fn (1 : Matrix (Fin a) (Fin a) ℝ) := by
  have := fn_mul_left A (1 : Matrix (Fin a) (Fin a) ℝ)
  rw [Matrix.mul_one] at this
  exact this.trans (mul_le_of_le_one_left (fn_nonneg _) h)

lemma homog_Md : Homog d 0 (fun (θ : Base m p) _ => θ.Md) :=
  Homog.const _ ⟨_, fn_nonneg _, fun _ hθ => fn_le_of_norm _ hθ.bd⟩

lemma homog_one : Homog d 0 (fun (_ : Base m p) _ => (1 : Matrix (Fin a) (Fin a) ℝ)) :=
  Homog.const _ ⟨_, fn_nonneg _, fun _ _ => le_rfl⟩

lemma homog_Pu : Homog d 0 (fun (θ : Base m p) _ => 1 - θ.Pu) :=
  Homog.const _ ⟨_, fn_nonneg _, fun _ hθ => fn_le_of_norm _ hθ.pu.compl.norm_le_one⟩

lemma homog_Pv : Homog d 0 (fun (θ : Base m p) _ => 1 - θ.Pv) :=
  Homog.const _ ⟨_, fn_nonneg _, fun _ hθ => fn_le_of_norm _ hθ.pv.compl.norm_le_one⟩

lemma homog_normal : Homog d 1 (fun (θ : Base m p) H => normal θ.Pu θ.Pv H) :=
  (homog_Pu.mul Homog.ident).mul homog_Pv

lemma homog_smul (r : ℝ) {j : ℕ}
    {J : Base m p → Matrix (Fin m) (Fin p) ℝ → Matrix (Fin a) (Fin b) ℝ} (h : Homog d j J) :
    Homog d j (fun θ H => r • J θ H) where
  cont θ := (h.cont θ).const_smul r
  hom θ t H := by simp only [h.hom, smul_comm r]
  poly θ H D x y := by
    obtain ⟨q, hq, h⟩ := h.poly θ H D x y
    refine ⟨Polynomial.C r * q, (Polynomial.natDegree_C_mul_le _ _).trans hq, fun s => ?_⟩
    rw [Polynomial.eval_mul, Polynomial.eval_C, ← h]; rfl
  bd := by
    obtain ⟨C, hC, h⟩ := h.bd
    refine ⟨|r| * C, by positivity, fun θ hθ H => ?_⟩
    rw [fn_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h θ hθ H) (abs_nonneg r)

lemma homog_jT : Homog d 1 (jT : Base m p → _ → _) := by
  have h := (Homog.ident (d := d) (m := m) (p := p)).add (homog_smul (-1) homog_normal)
  have e : (jT : Base m p → _ → _) = (fun _ H => H) + fun θ H => (-1 : ℝ) • normal θ.Pu θ.Pv H := by
    funext θ H
    simp only [jT, tang_eq, Pi.add_apply, neg_smul, one_smul, sub_eq_add_neg]
  rw [e]; exact h

lemma homog_jQ : Homog d 2 (jQ : Base m p → _ → _) := by
  have hI := Homog.ident (d := d) (m := m) (p := p)
  have h1 := (homog_Md (d := d) (m := m) (p := p)).transpose.mul hI.transpose |>.mul homog_normal
  have h2 := (homog_normal (d := d) (m := m) (p := p)).mul hI.transpose |>.mul homog_Md.transpose
  have h3 := homog_Pu.mul ((hI.mul homog_Md).mul hI) |>.mul homog_Pv
  exact (h1.add h2).add h3

lemma Adm.small' {θ : Base m p} {H E : Matrix (Fin m) (Fin p) ℝ} (h : Adm d θ H E) :
    ‖θ.Md * (E - θ.M)‖ ≤ 1 / 2 := by
  calc ‖θ.Md * (E - θ.M)‖ ≤ ‖θ.Md‖ * ‖E - θ.M‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * (2 * fn H) := mul_le_mul h.ok.bd ((opNorm_le_fn _).trans h.tr.err_le)
        (norm_nonneg _) zero_le_one
    _ ≤ 1 / 2 := by linarith [h.small]

lemma famB_spec {θ : Base m p} {H E : Matrix (Fin m) (Fin p) ℝ} (h : Adm d θ H E) :
    (1 + θ.Md * (E - θ.M)) * famB θ H E = 1 ∧ ‖famB θ H E‖ ≤ 2 := by
  obtain ⟨B, hB, hB2⟩ := exists_inv_one_add h.small'
  have : famB θ H E = B := Matrix.inv_eq_right_inv hB
  rw [this]
  exact ⟨hB, hB2⟩

lemma bigO_famB : BigO d 0 (famB : Fam m p p p) := by
  refine ⟨2 * fn (1 : Matrix (Fin p) (Fin p) ℝ), mul_nonneg zero_le_two (fn_nonneg _),
    fun θ H E h => ?_⟩
  have h1 := fn_mul_left (famB θ H E) (1 : Matrix (Fin p) (Fin p) ℝ)
  rw [Matrix.mul_one] at h1
  rw [pow_zero, mul_one]
  exact h1.trans (mul_le_mul_of_nonneg_right (famB_spec h).2 (fn_nonneg _))

lemma ex_neg {i k : ℕ} {X : Fam m p a b} (h : Ex d i k X) : Ex d i k (fun θ H E => -X θ H E) := by
  obtain ⟨J, h1, h2, h3⟩ := h
  refine ⟨fun j θ H => (-1 : ℝ) • J j θ H, fun j => homog_smul _ (h1 j),
    fun j hj => by funext θ H; simp [h2 j hj], ?_⟩
  obtain ⟨C, hC, h4⟩ := h3
  refine ⟨C, hC, fun θ H E hA => ?_⟩
  have e : -X θ H E - ∑ j ∈ Finset.range k, (-1 : ℝ) • J j θ H
      = -(X θ H E - ∑ j ∈ Finset.range k, J j θ H) := by
    rw [← Finset.smul_sum]; module
  beta_reduce
  rw [e, fn_neg]
  exact h4 θ H E hA

lemma ex_sub {i k : ℕ} {X Y : Fam m p a b} (h : Ex d i k X) (h' : Ex d i k Y) :
    Ex d i k (fun θ H E => X θ H E - Y θ H E) :=
  (h.add (ex_neg h')).congr fun _ _ _ _ => (sub_eq_add_neg _ _).symm

lemma ex_famR {k : ℕ} (h : Ex d 3 k (famS : Fam m p m p)) : Ex d 2 k (famR : Fam m p m p) :=
  ((h.mono (by norm_num) le_rfl).add (Ex.of_homog homog_jQ k)).congr fun θ H E _ => by
    simp only [famS, famR]; abel

lemma ex_famF {k : ℕ} (h : Ex d 3 k (famS : Fam m p m p)) : Ex d 1 k (famF : Fam m p m p) :=
  (((ex_famR h).mono (by norm_num) le_rfl).add (Ex.of_homog homog_jT k)).congr fun θ H E _ => by
    simp only [famF, famR]; abel

lemma ex_famN {k : ℕ} (h : Ex d 1 k (famF : Fam m p m p)) : Ex d 1 k (famN : Fam m p m p) :=
  (ex_sub (Ex.of_homog Homog.ident k) h).congr fun θ H E _ => by simp only [famF, famN]; abel

lemma ex_famB {k : ℕ} (h : Ex d 1 k (famF : Fam m p m p)) (hk : 1 ≤ k) :
    Ex d 0 k (famB : Fam m p p p) := by
  have key : ∀ j ≤ k, Ex d 0 j (famB : Fam m p p p) := by
    intro j
    induction j with
    | zero => exact fun _ => Ex.of_bigO bigO_famB
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : Ex d (0 + 1) k (fun (θ : Base m p) H E => θ.Md * famF θ H E) :=
        (Ex.of_homog homog_Md k).mul h (by omega) (by omega) hk
      have h3 : Ex d (0 + 1 + 0) (j + 1) (fun (θ : Base m p) H E =>
          θ.Md * famF θ H E * famB θ H E) := h2.mul h1 (by omega) (by omega) (by omega)
      refine (ex_sub (Ex.of_homog homog_one (j + 1)) (h3.mono (by omega) le_rfl)).congr
        fun θ H E hA => ?_
      have h4 := (famB_spec hA).1
      rw [Matrix.add_mul, Matrix.one_mul] at h4
      exact (eq_sub_of_add_eq h4).symm
  exact key k le_rfl

/-- One substitution raises the order by one. -/
lemma ex_step {k : ℕ} (hk : 3 ≤ k) (h : Ex d 3 k (famS : Fam m p m p)) :
    Ex d 3 (k + 1) (famS : Fam m p m p) := by
  have hR := ex_famR h
  have hF := ex_famF h
  have hN := ex_famN hF
  have hB := ex_famB hF (by omega)
  have hP : Ex d 1 (k + 1) (fun (θ : Base m p) H _ => jT θ H) := Ex.of_homog homog_jT (k + 1)
  have hD : Ex d 0 (k + 1) (fun (θ : Base m p) _ _ => θ.Md) := Ex.of_homog homog_Md (k + 1)
  have hU : Ex d 0 (k + 1) (fun (θ : Base m p) _ _ => 1 - θ.Pu) := Ex.of_homog homog_Pu (k + 1)
  have hV : Ex d 0 (k + 1) (fun (θ : Base m p) _ _ => 1 - θ.Pv) := Ex.of_homog homog_Pv (k + 1)
  have hDF := hD.mul hF (n := k) (by omega) (by omega) (by omega)
  have s1 := (hR.mul hD (n := k) (by omega) (by omega) (by omega)).mul hF (n := k + 1)
    (by omega) (by omega) (by omega)
  have s2 := (hP.mul hD (n := k + 1) (by omega) (by omega) (by omega)).mul hR (n := k + 1)
    (by omega) (by omega) (by omega)
  have s3 := (hF.mul (hDF.mul hB (n := k) (by omega) (by omega) (by omega)) (n := k + 1)
    (by omega) (by omega) (by omega)).mul hDF (n := k + 1) (by omega) (by omega) (by omega)
  have s4 := (hD.transpose.mul hR.transpose (n := k) (by omega) (by omega) (by omega)).mul hN
    (n := k + 1) (by omega) (by omega) (by omega)
  have s5 := (hD.transpose.mul hP.transpose (n := k + 1) (by omega) (by omega) (by omega)).mul hR
    (n := k + 1) (by omega) (by omega) (by omega)
  have s6 := (hN.mul hR.transpose (n := k + 1) (by omega) (by omega) (by omega)).mul hD.transpose
    (n := k + 1) (by omega) (by omega) (by omega)
  have s7 := (hR.mul hP.transpose (n := k + 1) (by omega) (by omega) (by omega)).mul hD.transpose
    (n := k + 1) (by omega) (by omega) (by omega)
  have s8 := (hD.transpose.mul hF.transpose (n := k) (by omega) (by omega) (by omega)).mul
    ((hN.mul hF.transpose (n := k + 1) (by omega) (by omega) (by omega)).mul hD.transpose
      (n := k + 1) (by omega) (by omega) (by omega)) (n := k + 1) (by omega) (by omega) (by omega)
  have s9 := (hU.mul (ex_sub ((s1.mono (i' := 3) (by omega) le_rfl).add
    (s2.mono (i' := 3) (by omega) le_rfl)) (s3.mono (i' := 3) (by omega) le_rfl)) (n := k + 1)
    (by omega) (by omega) (by omega)).mul hV (n := k + 1) (by omega) (by omega) (by omega)
  have s10 := ((s9.mono (i' := 3) (by omega) le_rfl).add
    (ex_sub (s4.mono (i' := 3) (by omega) le_rfl) (s5.mono (i' := 3) (by omega) le_rfl))).add
    (ex_sub (s6.mono (i' := 3) (by omega) le_rfl) (s7.mono (i' := 3) (by omega) le_rfl)) |>.add
    (s8.mono (i' := 3) (by omega) le_rfl)
  exact s10.congr fun θ H E hA => (hA.ok.second_identity hA.tr (famB_spec hA).1).symm

theorem ex_famS (k : ℕ) (hk : 3 ≤ k) : Ex d 3 k (famS : Fam m p m p) := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine Ex.of_bigO ⟨160, by norm_num, fun θ H E hA => ?_⟩
    have := hA.ok.second_order hA.tr
    rwa [one_pow, mul_one] at this
  | succ k hk ih => exact ex_step hk ih

/-! ### The expansion at scale one -/

/-- The terms of the expansion: tangent, quadratic, then the terms `J` of the remainder. -/
def jetL (J : ℕ → Base m p → Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ) (j : ℕ) :
    Base m p → Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ :=
  if j = 1 then jT else if j = 2 then jQ else J j

lemma sum_jetL {J : ℕ → Base m p → Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ}
    (hJ : ∀ j < 3, J j = 0) (K : ℕ) (θ : Base m p) (H : Matrix (Fin m) (Fin p) ℝ) :
    ∑ j ∈ Finset.range (3 + K), jetL J j θ H
      = jT θ H + jQ θ H + ∑ j ∈ Finset.range (3 + K), J j θ H := by
  rw [Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∀ x, jetL J (3 + x) = J (3 + x) := fun x => by
    rw [jetL, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [h1, Finset.sum_range_succ, Finset.sum_range_zero, hJ 0 (by norm_num),
    hJ 1 (by norm_num), hJ 2 (by norm_num), Pi.zero_apply]
  simp [jetL, hJ 0 (by norm_num)]

/-- What the expansion provides at `κ = 1`. -/
theorem jets_one (d : ℕ) (k : ℕ) (hk : 1 ≤ k) : ∃ C ≥ 0,
    ∃ J : ℕ → Base m p → Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ,
      (∀ j, Homog d j (J j)) ∧ (∀ j, k < j → J j = 0) ∧ J 1 = jT ∧ (2 ≤ k → J 2 = jQ) ∧
      (∀ j, ∀ θ : Base m p, θ.Ok d → ∀ H, fn (J j θ H) ≤ C * fn H ^ j) ∧
      ∀ θ : Base m p, θ.Ok d → ∀ H E, Trunc d θ.M E H →
        fn (E - θ.M - ∑ j ∈ Finset.Icc 1 k, J j θ H) ≤ C * fn H ^ (k + 1) := by
  obtain ⟨J, h1, h2, h3⟩ := ex_famS (m := m) (p := p) (d := d) (3 + k) (by omega)
  have hL : ∀ j, Homog d j (jetL J j) := by
    intro j
    unfold jetL
    split_ifs with a b
    · subst a; exact homog_jT
    · subst b; exact homog_jQ
    · exact h1 j
  have hL0 : jetL J 0 = 0 := by simp [jetL, h2 0 (by norm_num)]
  -- the expansion to order `k`
  have h4 : BigO d (k + 1) (fun (θ : Base m p) H (_ : Matrix (Fin m) (Fin p) ℝ) =>
      ∑ j ∈ Finset.Ico (k + 1) (3 + k), jetL J j θ H) :=
    BigO.sum _ (fun j θ H _ => jetL J j θ H) fun j hj =>
      (hL j).bigO.mono (Finset.mem_Ico.1 hj).1
  obtain ⟨C₁, hC₁, h5⟩ := (h3.mono (by omega : k + 1 ≤ 3 + k)).add h4
  have h6 : ∀ (θ : Base m p) H E, Adm d θ H E →
      fn (E - θ.M - ∑ j ∈ Finset.Icc 1 k, jetL J j θ H) ≤ C₁ * fn H ^ (k + 1) := by
    intro θ H E hA
    have h7 := h5 θ H E hA
    have e : famS θ H E - ∑ j ∈ Finset.range (3 + k), J j θ H
        + ∑ j ∈ Finset.Ico (k + 1) (3 + k), jetL J j θ H
        = E - θ.M - ∑ j ∈ Finset.Icc 1 k, jetL J j θ H := by
      have e1 := sum_jetL h2 k θ H
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ 3 + k),
        Finset.sum_range_eq_add_Ico _ (by omega : 0 < k + 1), hL0] at e1
      have e2 : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by ext; simp
      rw [e2] at e1
      simp only [Pi.zero_apply, zero_add] at e1
      have e3 := eq_sub_of_add_eq e1
      rw [e3, famS]
      abel
    beta_reduce at h7
    rwa [e] at h7
  choose c hc hcb using fun j => (hL j).bd
  set C₂ := ∑ j ∈ Finset.range (k + 1), c j with hC₂
  have hC₂0 : 0 ≤ C₂ := Finset.sum_nonneg fun j _ => hc j
  have hcC : ∀ j ≤ k, c j ≤ C₂ := fun j hj =>
    Finset.single_le_sum (f := c) (fun i _ => hc i) (Finset.mem_range.2 (by omega))
  set C := C₁ + C₂ + 2 * 4 ^ (k + 1) + k * (C₂ * 4 ^ (k + 1)) with hC
  have hC0 : 0 ≤ C := by positivity
  have hle1 : C₁ ≤ C := by
    have : 0 ≤ C₂ + 2 * 4 ^ (k + 1) + k * (C₂ * 4 ^ (k + 1)) := by positivity
    linarith
  have hle2 : C₂ ≤ C := by
    have : 0 ≤ C₁ + 2 * 4 ^ (k + 1) + k * (C₂ * 4 ^ (k + 1)) := by positivity
    linarith
  have hsum : ∀ θ H, ∑ j ∈ Finset.Icc 1 k, (if j ≤ k then jetL J j else 0) θ H
      = ∑ j ∈ Finset.Icc 1 k, jetL J j θ H := fun θ H =>
    Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_Icc.1 hj).2]
  refine ⟨C, hC0, fun j => if j ≤ k then jetL J j else 0, fun j => ?_, fun j hj => ?_, ?_, ?_,
    fun j θ hθ H => ?_, fun θ hθ H E ht => ?_⟩
  · by_cases h : j ≤ k
    · simpa [h] using hL j
    · simpa [h] using Homog.zero
  · exact ite_eq_right (by omega)
  · simp [hk, jetL]
  · intro h; simp [h, jetL]
  · by_cases h : j ≤ k
    · simp only [h, ite_true]
      exact (hcb j θ hθ H).trans (mul_le_mul_of_nonneg_right ((hcC j h).trans hle2)
        (pow_nonneg (fn_nonneg _) _))
    · simp only [h, ite_false, Pi.zero_apply, fn_zero]
      exact mul_nonneg hC0 (pow_nonneg (fn_nonneg _) _)
  · rw [hsum]
    have hη := fn_nonneg H
    by_cases hs : fn H ≤ 1 / 4
    · exact (h6 θ H E ⟨hθ, ht, hs⟩).trans (mul_le_mul_of_nonneg_right hle1 (pow_nonneg hη _))
    push Not at hs
    have hpow : ∀ j ≤ k, fn H ^ j ≤ 4 ^ (k + 1) * fn H ^ (k + 1) := by
      intro j hj
      rw [← mul_pow]
      have h8 : 1 ≤ 4 * fn H := by linarith
      calc fn H ^ j ≤ (4 * fn H) ^ j := pow_le_pow_left₀ hη (by linarith) j
        _ ≤ (4 * fn H) ^ (k + 1) := pow_le_pow_right₀ h8 (by omega)
    have h8 := fn_sub_le (E - θ.M) (∑ j ∈ Finset.Icc 1 k, jetL J j θ H)
    have h9 : fn (∑ j ∈ Finset.Icc 1 k, jetL J j θ H)
        ≤ k * (C₂ * 4 ^ (k + 1)) * fn H ^ (k + 1) := by
      refine (fn_sum_le _ _).trans ?_
      calc ∑ j ∈ Finset.Icc 1 k, fn (jetL J j θ H)
          ≤ ∑ j ∈ Finset.Icc 1 k, C₂ * (4 ^ (k + 1) * fn H ^ (k + 1)) := by
            refine Finset.sum_le_sum fun j hj => (hcb j θ hθ H).trans ?_
            have hj' := (Finset.mem_Icc.1 hj).2
            exact mul_le_mul (hcC j hj') (hpow j hj') (pow_nonneg hη _) hC₂0
        _ = _ := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]; ring
    have h10 := ht.err_le
    have h11 := hpow 1 hk
    rw [pow_one] at h11
    have h12 : 0 ≤ (C₁ + C₂) * fn H ^ (k + 1) := by positivity
    rw [hC]
    linarith

/-! ### The expansion at every scale -/

lemma PInv.scale {M : Matrix (Fin m) (Fin p) ℝ} {Md : Matrix (Fin p) (Fin m) ℝ}
    {Pu : Matrix (Fin m) (Fin m) ℝ} {Pv : Matrix (Fin p) (Fin p) ℝ} {κ : ℝ}
    (h : PInv d M Md Pu Pv κ) (hκ : 0 < κ) : PInv d (κ • M) (κ⁻¹ • Md) Pu Pv 1 where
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

lemma Trunc.scale {M E H : Matrix (Fin m) (Fin p) ℝ} (h : Trunc d M E H) (κ : ℝ) :
    Trunc d (κ • M) (κ • E) (κ • H) := by
  have e : κ • M + κ • H - κ • E = κ • (M + H - E) := by rw [smul_sub, smul_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : κ • E = (κ • (1 : Matrix (Fin m) (Fin m) ℝ)) * E := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    rw [this]; exact (Matrix.rank_mul_le_right _ _).trans h.rank
  · rw [e, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, h.left, smul_zero, smul_zero]
  · rw [e, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, h.right, smul_zero, smul_zero]
  · rw [e, fn_smul, fn_smul]; exact mul_le_mul_of_nonneg_left h.disc (abs_nonneg _)

lemma tang_smul (Pu : Matrix (Fin m) (Fin m) ℝ) (Pv : Matrix (Fin p) (Fin p) ℝ) (r : ℝ)
    (H : Matrix (Fin m) (Fin p) ℝ) : tang Pu Pv (r • H) = r • tang Pu Pv H := by
  simp only [tang, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]

lemma quad_scale (Md : Matrix (Fin p) (Fin m) ℝ) (Pu : Matrix (Fin m) (Fin m) ℝ)
    (Pv : Matrix (Fin p) (Fin p) ℝ) {κ : ℝ} (hκ : κ ≠ 0) (H : Matrix (Fin m) (Fin p) ℝ) :
    κ⁻¹ • quad (κ⁻¹ • Md) Pu Pv (κ • H) = quad Md Pu Pv H := by
  simp only [quad, normal, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have e : κ⁻¹ * (κ⁻¹ * (κ * κ)) = 1 := by field_simp
  have e' : κ⁻¹ * (κ * (κ * κ⁻¹)) = 1 := by field_simp
  simp only [smul_add, smul_smul]
  ring_nf
  simp [hκ]

/-- **Expansion of the truncation error to every order.**  The terms `J j` are homogeneous of
degree `j` and polynomials of degree at most `j` along every line. -/
theorem truncation_jets_poly {m p d : ℕ} (k : ℕ) (hk : 1 ≤ k) : ∃ C ≥ 0,
    ∀ {M : Matrix (Fin m) (Fin p) ℝ} {Md : Matrix (Fin p) (Fin m) ℝ}
      {Pu : Matrix (Fin m) (Fin m) ℝ} {Pv : Matrix (Fin p) (Fin p) ℝ} {κ : ℝ},
      PInv d M Md Pu Pv κ →
      ∃ J : ℕ → Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ,
        (∀ j, Continuous (J j)) ∧ (∀ j (c : ℝ) H, J j (c • H) = c ^ j • J j H) ∧
        (∀ j H D x y, ∃ q : Polynomial ℝ, q.natDegree ≤ j ∧
          ∀ s : ℝ, J j (H + s • D) x y = q.eval s) ∧
        J 1 = tang Pu Pv ∧ (2 ≤ k → J 2 = quad Md Pu Pv) ∧
        (∀ j ≥ 1, ∀ H, fn (J j H) ≤ C * κ ^ (j - 1) * fn H ^ j) ∧
        ∀ H E, Trunc d M E H →
          fn (E - M - ∑ j ∈ Finset.Icc 1 k, J j H) ≤ C * κ ^ k * fn H ^ (k + 1) := by
  obtain ⟨C, hC, J, h1, h2, h3, h4, h5, h6⟩ := jets_one (m := m) (p := p) d k hk
  refine ⟨C, hC, fun {M Md Pu Pv κ} h => ?_⟩
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans h.bd
  rcases hκ0.eq_or_lt with hκ | hκ
  · -- `κ = 0`: everything vanishes
    subst hκ
    have hMd : Md = 0 := norm_eq_zero.1 (le_antisymm h.bd (norm_nonneg _))
    have hPu : Pu = 0 := by rw [← h.hu, hMd, Matrix.mul_zero]
    have hPv : Pv = 0 := by rw [← h.hv, hMd, Matrix.zero_mul]
    have hM : M = 0 := by rw [← h.mr, hPv, Matrix.mul_zero]
    have hd : d ≤ 0 := by simpa [hPv] using h.rk
    refine ⟨fun _ _ => 0, fun _ => continuous_const, by simp, fun j _ _ _ _ => ⟨0, by simp, by simp⟩,
      ?_, fun _ => ?_, fun j _ H => ?_, fun H E ht => ?_⟩
    · funext H; simp [tang, hPu, hPv]
    · funext H; simp [quad, hMd]
    · rw [fn_zero]; exact mul_nonneg (mul_nonneg hC (pow_nonneg le_rfl _))
        (pow_nonneg (fn_nonneg _) _)
    · have hE : E = 0 := by
        obtain ⟨V, hV⟩ := exists_isRightSVD E
        have h1 := mul_topProj_of_rank_le hV (r := 0) (ht.rank.trans hd)
        rw [← h1]
        ext i j
        simp [topProj]
      simp only [hE, hM, sub_self, Finset.sum_const_zero, fn_zero]
      exact mul_nonneg (mul_nonneg hC (pow_nonneg le_rfl _)) (pow_nonneg (fn_nonneg _) _)
  · set θ : Base m p := ⟨κ • M, κ⁻¹ • Md, Pu, Pv⟩ with hθ
    have hok : θ.Ok d := h.scale hκ
    have habs : |κ⁻¹| = κ⁻¹ := abs_of_pos (inv_pos.2 hκ)
    have hfn : ∀ H : Matrix (Fin m) (Fin p) ℝ, fn (κ • H) = κ * fn H := fun H => by
      rw [fn_smul, abs_of_pos hκ]
    refine ⟨fun j H => κ⁻¹ • J j θ (κ • H), fun j => ?_, fun j c H => ?_, fun j H D x y => ?_,
      ?_, fun hk2 => ?_, fun j hj H => ?_, fun H E ht => ?_⟩
    · exact (((h1 j).cont θ).comp (continuous_const_smul κ)).const_smul κ⁻¹
    · beta_reduce
      rw [smul_comm κ c, (h1 j).hom, smul_comm]
    · obtain ⟨q, hq, h⟩ := (h1 j).poly θ (κ • H) (κ • D) x y
      refine ⟨Polynomial.C κ⁻¹ * q, (Polynomial.natDegree_C_mul_le _ _).trans hq, fun s => ?_⟩
      have e : κ • (H + s • D) = κ • H + s • κ • D := by rw [smul_add, smul_comm κ s]
      rw [Polynomial.eval_mul, Polynomial.eval_C, ← h, ← e]; rfl
    · funext H
      beta_reduce
      rw [h3, jT, tang_smul, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
    · funext H
      beta_reduce
      rw [h4 hk2, jQ]
      exact quad_scale Md Pu Pv hκ.ne' H
    · rw [fn_smul, habs, inv_mul_le_iff₀ hκ]
      refine (h5 j θ hok _).trans (le_of_eq ?_)
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [hfn, mul_pow, Nat.add_sub_cancel, pow_succ κ]; ring
    · have h7 := h6 θ hok _ _ (ht.scale κ)
      have e : E - M - ∑ j ∈ Finset.Icc 1 k, κ⁻¹ • J j θ (κ • H)
          = κ⁻¹ • (κ • E - κ • M - ∑ j ∈ Finset.Icc 1 k, J j θ (κ • H)) := by
        rw [smul_sub, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul, one_smul,
          Finset.smul_sum]
      rw [e, fn_smul, habs, inv_mul_le_iff₀ hκ]
      refine h7.trans (le_of_eq ?_)
      rw [hfn, mul_pow, pow_succ κ]; ring

/-- **Expansion of the truncation error to every order.** -/
theorem truncation_jets {m p d : ℕ} (k : ℕ) (hk : 1 ≤ k) : ∃ C ≥ 0,
    ∀ {M : Matrix (Fin m) (Fin p) ℝ} {Md : Matrix (Fin p) (Fin m) ℝ}
      {Pu : Matrix (Fin m) (Fin m) ℝ} {Pv : Matrix (Fin p) (Fin p) ℝ} {κ : ℝ},
      PInv d M Md Pu Pv κ →
      ∃ J : ℕ → Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ,
        (∀ j, Continuous (J j)) ∧ (∀ j (c : ℝ) H, J j (c • H) = c ^ j • J j H) ∧
        J 1 = tang Pu Pv ∧ (2 ≤ k → J 2 = quad Md Pu Pv) ∧
        (∀ j ≥ 1, ∀ H, fn (J j H) ≤ C * κ ^ (j - 1) * fn H ^ j) ∧
        ∀ H E, Trunc d M E H →
          fn (E - M - ∑ j ∈ Finset.Icc 1 k, J j H) ≤ C * κ ^ k * fn H ^ (k + 1) := by
  obtain ⟨C, hC, h⟩ := truncation_jets_poly (m := m) (p := p) (d := d) k hk
  refine ⟨C, hC, fun {M Md Pu Pv κ} hP => ?_⟩
  obtain ⟨J, a1, a2, _, a3, a4, a5, a6⟩ := h hP
  exact ⟨J, a1, a2, a3, a4, a5, a6⟩

end JepaIsotropy
