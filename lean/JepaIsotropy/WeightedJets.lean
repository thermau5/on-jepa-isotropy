import JepaIsotropy.Expansion

/-!
# The truncation error to fourth order (Lemma C.1, Part 2)

The terms `cubic` and `quartic` of degree three and four of `[M + H]_d - M`, written out from the
identities of `Expansion.lean`, and the bound `‖M†‖⁴ ‖H‖⁵` for the rest.  The case `‖M†‖ ≤ 1` is
enough, because the general case follows by scaling.
-/

namespace JepaIsotropy

open Matrix
open scoped Matrix.Norms.L2Operator

variable {m p q d : ℕ}

/-! ### Families of matrices of a given order -/

section order

variable {ι : Type*} {h : ι → ℝ}

/-- `‖f i‖_F ≤ C (h i)^k` for one constant `C`. -/
def BO (h : ι → ℝ) (k : ℕ) (f : ι → Matrix (Fin m) (Fin p) ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ i, fn (f i) ≤ C * h i ^ k

lemma w_fn_mul_le (A : Matrix (Fin m) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) :
    fn (A * B) ≤ fn A * fn B :=
  (fn_mul_right A B).trans (mul_le_mul_of_nonneg_left (opNorm_le_fn B) (fn_nonneg A))

lemma BO.mul {a b c : ℕ} {f : ι → Matrix (Fin m) (Fin p) ℝ} {g : ι → Matrix (Fin p) (Fin q) ℝ}
    (hf : BO h a f) (hg : BO h b g) (e : a + b = c) : BO h c fun i => f i * g i := by
  obtain ⟨C, hC, h1⟩ := hf
  obtain ⟨D, hD, h2⟩ := hg
  refine ⟨C * D, mul_nonneg hC hD, fun i => (w_fn_mul_le _ _).trans ?_⟩
  calc fn (f i) * fn (g i) ≤ (C * h i ^ a) * (D * h i ^ b) :=
        mul_le_mul (h1 i) (h2 i) (fn_nonneg _) ((fn_nonneg _).trans (h1 i))
    _ = C * D * h i ^ c := by rw [← e, pow_add]; ring

variable {k : ℕ} {f g : ι → Matrix (Fin m) (Fin p) ℝ}

lemma BO.add (hf : BO h k f) (hg : BO h k g) : BO h k fun i => f i + g i := by
  obtain ⟨C, hC, h1⟩ := hf
  obtain ⟨D, hD, h2⟩ := hg
  exact ⟨C + D, add_nonneg hC hD, fun i => (fn_add_le _ _).trans (by
    rw [add_mul]; exact add_le_add (h1 i) (h2 i))⟩

lemma BO.sub (hf : BO h k f) (hg : BO h k g) : BO h k fun i => f i - g i := by
  obtain ⟨C, hC, h1⟩ := hf
  obtain ⟨D, hD, h2⟩ := hg
  exact ⟨C + D, add_nonneg hC hD, fun i => (fn_sub_le _ _).trans (by
    rw [add_mul]; exact add_le_add (h1 i) (h2 i))⟩

lemma BO.zero : BO h k fun _ => (0 : Matrix (Fin m) (Fin p) ℝ) := by
  refine ⟨0, le_rfl, fun i => ?_⟩
  have : fn (0 : Matrix (Fin m) (Fin p) ℝ) = 0 := by
    have : ofM (0 : Matrix (Fin m) (Fin p) ℝ) = 0 := rfl
    rw [fn, this, norm_zero]
  rw [this, zero_mul]

lemma BO.neg (hf : BO h k f) : BO h k fun i => -f i := by
  have := (BO.zero (h := h) (k := k)).sub hf
  simpa only [zero_sub] using this

lemma BO.transpose (hf : BO h k f) : BO h k fun i => (f i)ᵀ := by
  obtain ⟨C, hC, h1⟩ := hf
  exact ⟨C, hC, fun i => by rw [fn_transpose]; exact h1 i⟩

lemma BO.succ (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1) (hf : BO h (k + 1) f) : BO h k f := by
  obtain ⟨C, hC, h1⟩ := hf
  refine ⟨C, hC, fun i => (h1 i).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  exact pow_le_pow_of_le_one (hh i).1 (hh i).2 (Nat.le_succ k)

lemma BO.of_opNorm {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i, ‖f i‖ ≤ c) : BO h 0 f := by
  refine ⟨fn (1 : Matrix (Fin m) (Fin m) ℝ) * c, mul_nonneg (fn_nonneg _) hc, fun i => ?_⟩
  have h1 := fn_mul_right (1 : Matrix (Fin m) (Fin m) ℝ) (f i)
  rw [Matrix.one_mul] at h1
  rw [pow_zero, mul_one]
  exact h1.trans (mul_le_mul_of_nonneg_left (hf i) (fn_nonneg _))

lemma BO.congr (hf : BO h k f) (e : ∀ i, f i = g i) : BO h k g := by
  rwa [show g = f from (funext e).symm]

/-! ### Expansions with remainder of order three, four and five -/

/-- `f = f₁ + f₂ + O(h³)`. -/
structure E3 (h : ι → ℝ) (f f1 f2 : ι → Matrix (Fin m) (Fin p) ℝ) : Prop where
  b1 : BO h 1 f1
  b2 : BO h 2 f2
  r : BO h 3 fun i => f i - f1 i - f2 i

/-- `f = f₁ + f₂ + f₃ + O(h⁴)`. -/
structure E4 (h : ι → ℝ) (f f1 f2 f3 : ι → Matrix (Fin m) (Fin p) ℝ) : Prop where
  b1 : BO h 1 f1
  b2 : BO h 2 f2
  b3 : BO h 3 f3
  r : BO h 4 fun i => f i - f1 i - f2 i - f3 i

/-- `f = f₁ + f₂ + f₃ + f₄ + O(h⁵)`. -/
structure E5 (h : ι → ℝ) (f f1 f2 f3 f4 : ι → Matrix (Fin m) (Fin p) ℝ) : Prop where
  b1 : BO h 1 f1
  b2 : BO h 2 f2
  b3 : BO h 3 f3
  b4 : BO h 4 f4
  r : BO h 5 fun i => f i - f1 i - f2 i - f3 i - f4 i

variable {f1 f2 f3 f4 g1 g2 g3 g4 : ι → Matrix (Fin m) (Fin p) ℝ}

lemma E3.o2 (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1) (a : E3 h f f1 f2) : BO h 2 fun i => f i - f1 i :=
  ((a.r.succ hh).add a.b2).congr fun i => by abel

lemma E3.o1 (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1) (a : E3 h f f1 f2) : BO h 1 f :=
  (((a.o2 hh).succ hh).add a.b1).congr fun i => by abel

lemma E4.toE3 (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1) (a : E4 h f f1 f2 f3) : E3 h f f1 f2 :=
  ⟨a.b1, a.b2, ((a.r.succ hh).add a.b3).congr fun i => by abel⟩

lemma E5.toE4 (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1) (a : E5 h f f1 f2 f3 f4) : E4 h f f1 f2 f3 :=
  ⟨a.b1, a.b2, a.b3, ((a.r.succ hh).add a.b4).congr fun i => by abel⟩

lemma E4.add (a : E4 h f f1 f2 f3) (b : E4 h g g1 g2 g3) :
    E4 h (fun i => f i + g i) (fun i => f1 i + g1 i) (fun i => f2 i + g2 i)
      (fun i => f3 i + g3 i) :=
  ⟨a.b1.add b.b1, a.b2.add b.b2, a.b3.add b.b3, (a.r.add b.r).congr fun i => by abel⟩

lemma E4.sub (a : E4 h f f1 f2 f3) (b : E4 h g g1 g2 g3) :
    E4 h (fun i => f i - g i) (fun i => f1 i - g1 i) (fun i => f2 i - g2 i)
      (fun i => f3 i - g3 i) :=
  ⟨a.b1.sub b.b1, a.b2.sub b.b2, a.b3.sub b.b3, (a.r.sub b.r).congr fun i => by abel⟩

lemma E5.add (a : E5 h f f1 f2 f3 f4) (b : E5 h g g1 g2 g3 g4) :
    E5 h (fun i => f i + g i) (fun i => f1 i + g1 i) (fun i => f2 i + g2 i)
      (fun i => f3 i + g3 i) (fun i => f4 i + g4 i) :=
  ⟨a.b1.add b.b1, a.b2.add b.b2, a.b3.add b.b3, a.b4.add b.b4,
    (a.r.add b.r).congr fun i => by abel⟩

lemma E5.sub (a : E5 h f f1 f2 f3 f4) (b : E5 h g g1 g2 g3 g4) :
    E5 h (fun i => f i - g i) (fun i => f1 i - g1 i) (fun i => f2 i - g2 i)
      (fun i => f3 i - g3 i) (fun i => f4 i - g4 i) :=
  ⟨a.b1.sub b.b1, a.b2.sub b.b2, a.b3.sub b.b3, a.b4.sub b.b4,
    (a.r.sub b.r).congr fun i => by abel⟩

lemma E3.lin (hf : BO h 1 f) : E3 h f f fun _ => 0 :=
  ⟨hf, BO.zero, BO.zero.congr fun i => by abel⟩

lemma E3.sub (a : E3 h f f1 f2) (b : E3 h g g1 g2) :
    E3 h (fun i => f i - g i) (fun i => f1 i - g1 i) (fun i => f2 i - g2 i) :=
  ⟨a.b1.sub b.b1, a.b2.sub b.b2, (a.r.sub b.r).congr fun i => by abel⟩

lemma E4.lin (hf : BO h 1 f) : E4 h f f (fun _ => 0) fun _ => 0 :=
  ⟨hf, BO.zero, BO.zero, BO.zero.congr fun i => by abel⟩

lemma E5.lin (hf : BO h 1 f) : E5 h f f (fun _ => 0) (fun _ => 0) fun _ => 0 :=
  ⟨hf, BO.zero, BO.zero, BO.zero, BO.zero.congr fun i => by abel⟩

lemma E4.small (hf : BO h 4 f) : E4 h f (fun _ => 0) (fun _ => 0) fun _ => 0 :=
  ⟨BO.zero, BO.zero, BO.zero, hf.congr fun i => by abel⟩

lemma E5.small (hf : BO h 5 f) : E5 h f (fun _ => 0) (fun _ => 0) (fun _ => 0) fun _ => 0 :=
  ⟨BO.zero, BO.zero, BO.zero, BO.zero, hf.congr fun i => by abel⟩

lemma E3.tr (a : E3 h f f1 f2) :
    E3 h (fun i => (f i)ᵀ) (fun i => (f1 i)ᵀ) fun i => (f2 i)ᵀ :=
  ⟨a.b1.transpose, a.b2.transpose, a.r.transpose.congr fun i => by
    simp only [Matrix.transpose_sub]⟩

lemma E4.tr (a : E4 h f f1 f2 f3) :
    E4 h (fun i => (f i)ᵀ) (fun i => (f1 i)ᵀ) (fun i => (f2 i)ᵀ) fun i => (f3 i)ᵀ :=
  ⟨a.b1.transpose, a.b2.transpose, a.b3.transpose, a.r.transpose.congr fun i => by
    simp only [Matrix.transpose_sub]⟩

lemma E3.lc {n : ℕ} {L : ι → Matrix (Fin n) (Fin m) ℝ} (hL : BO h 0 L) (a : E3 h f f1 f2) :
    E3 h (fun i => L i * f i) (fun i => L i * f1 i) fun i => L i * f2 i :=
  ⟨hL.mul a.b1 rfl, hL.mul a.b2 rfl, (hL.mul a.r rfl).congr fun i => by
    simp only [Matrix.mul_sub]⟩

lemma E3.rc {n : ℕ} {L : ι → Matrix (Fin p) (Fin n) ℝ} (hL : BO h 0 L) (a : E3 h f f1 f2) :
    E3 h (fun i => f i * L i) (fun i => f1 i * L i) fun i => f2 i * L i :=
  ⟨a.b1.mul hL rfl, a.b2.mul hL rfl, (a.r.mul hL rfl).congr fun i => by
    simp only [Matrix.sub_mul]⟩

lemma E4.lc {n : ℕ} {L : ι → Matrix (Fin n) (Fin m) ℝ} (hL : BO h 0 L) (a : E4 h f f1 f2 f3) :
    E4 h (fun i => L i * f i) (fun i => L i * f1 i) (fun i => L i * f2 i) fun i => L i * f3 i :=
  ⟨hL.mul a.b1 rfl, hL.mul a.b2 rfl, hL.mul a.b3 rfl, (hL.mul a.r rfl).congr fun i => by
    simp only [Matrix.mul_sub]⟩

lemma E4.rc {n : ℕ} {L : ι → Matrix (Fin p) (Fin n) ℝ} (hL : BO h 0 L) (a : E4 h f f1 f2 f3) :
    E4 h (fun i => f i * L i) (fun i => f1 i * L i) (fun i => f2 i * L i) fun i => f3 i * L i :=
  ⟨a.b1.mul hL rfl, a.b2.mul hL rfl, a.b3.mul hL rfl, (a.r.mul hL rfl).congr fun i => by
    simp only [Matrix.sub_mul]⟩

lemma E5.lc {n : ℕ} {L : ι → Matrix (Fin n) (Fin m) ℝ} (hL : BO h 0 L)
    (a : E5 h f f1 f2 f3 f4) :
    E5 h (fun i => L i * f i) (fun i => L i * f1 i) (fun i => L i * f2 i) (fun i => L i * f3 i)
      fun i => L i * f4 i :=
  ⟨hL.mul a.b1 rfl, hL.mul a.b2 rfl, hL.mul a.b3 rfl, hL.mul a.b4 rfl,
    (hL.mul a.r rfl).congr fun i => by simp only [Matrix.mul_sub]⟩

lemma E5.rc {n : ℕ} {L : ι → Matrix (Fin p) (Fin n) ℝ} (hL : BO h 0 L)
    (a : E5 h f f1 f2 f3 f4) :
    E5 h (fun i => f i * L i) (fun i => f1 i * L i) (fun i => f2 i * L i) (fun i => f3 i * L i)
      fun i => f4 i * L i :=
  ⟨a.b1.mul hL rfl, a.b2.mul hL rfl, a.b3.mul hL rfl, a.b4.mul hL rfl,
    (a.r.mul hL rfl).congr fun i => by simp only [Matrix.sub_mul]⟩

lemma E3.mul {k1 k2 k : ι → Matrix (Fin p) (Fin q) ℝ} (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1)
    (a : E3 h f f1 f2) (b : E3 h k k1 k2) :
    E4 h (fun i => f i * k i) (fun _ => 0) (fun i => f1 i * k1 i)
      fun i => f1 i * k2 i + f2 i * k1 i := by
  refine ⟨BO.zero, a.b1.mul b.b1 rfl, (a.b1.mul b.b2 rfl).add (a.b2.mul b.b1 rfl), ?_⟩
  refine (((a.b1.mul b.r rfl).add (a.b2.mul (b.o2 hh) rfl)).add
    (a.r.mul (b.o1 hh) rfl)).congr fun i => ?_
  simp only [Matrix.mul_sub, Matrix.sub_mul]
  abel

lemma E4.mul {k1 k2 k3 k : ι → Matrix (Fin p) (Fin q) ℝ} (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1)
    (a : E4 h f f1 f2 f3) (b : E4 h k k1 k2 k3) :
    E5 h (fun i => f i * k i) (fun _ => 0) (fun i => f1 i * k1 i)
      (fun i => f1 i * k2 i + f2 i * k1 i)
      fun i => f1 i * k3 i + f2 i * k2 i + f3 i * k1 i := by
  have b' := b.toE3 hh
  refine ⟨BO.zero, a.b1.mul b.b1 rfl, (a.b1.mul b.b2 rfl).add (a.b2.mul b.b1 rfl),
    ((a.b1.mul b.b3 rfl).add (a.b2.mul b.b2 rfl)).add (a.b3.mul b.b1 rfl), ?_⟩
  refine ((((a.b1.mul b.r rfl).add (a.b2.mul b'.r rfl)).add
    (a.b3.mul (b'.o2 hh) rfl)).add (a.r.mul (b'.o1 hh) rfl)).congr fun i => ?_
  simp only [Matrix.mul_sub, Matrix.sub_mul]
  abel

end order

/-! ### The cubic and the quartic term -/

/-- The term of degree three of the truncation error, from the terms `T` and `Q` of degree one and
two and the normal block `D`. -/
def cub (K : Matrix (Fin p) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (T Q D : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  P * (T * K * Q + Q * K * T - T * K * T * (K * T)) * R
    + Kᵀ * (Qᵀ * D - Tᵀ * Q) + (D * Qᵀ - Q * Tᵀ) * Kᵀ + Kᵀ * Tᵀ * D * (Tᵀ * Kᵀ)

/-- The term of degree four, from the terms `T`, `Q`, `J` of degree one, two and three and `D`. -/
def quar (K : Matrix (Fin p) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (T Q J D : Matrix (Fin m) (Fin p) ℝ) :
    Matrix (Fin m) (Fin p) ℝ :=
  P * ((T * K * J + Q * K * Q + J * K * T)
      - (T * K * T * (K * Q) + (T * K * Q + Q * K * T) * (K * T))
      + T * K * T * (K * T * (K * T))) * R
    + (Kᵀ * Jᵀ * D - Kᵀ * Qᵀ * Q - Kᵀ * Tᵀ * J)
    + (D * (Jᵀ * Kᵀ) - Q * (Qᵀ * Kᵀ) - J * (Tᵀ * Kᵀ))
    + (Kᵀ * Tᵀ * D * (Qᵀ * Kᵀ) + (Kᵀ * Qᵀ * D - Kᵀ * Tᵀ * Q) * (Tᵀ * Kᵀ))

/-- The term of degree three of `[M + H]_d - M`. -/
def cubic (Md : Matrix (Fin p) (Fin m) ℝ) (Pu : Matrix (Fin m) (Fin m) ℝ)
    (Pv : Matrix (Fin p) (Fin p) ℝ) (H : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  cub Md (1 - Pu) (1 - Pv) (tang Pu Pv H) (quad Md Pu Pv H) (normal Pu Pv H)

/-- The term of degree four of `[M + H]_d - M`. -/
def quartic (Md : Matrix (Fin p) (Fin m) ℝ) (Pu : Matrix (Fin m) (Fin m) ℝ)
    (Pv : Matrix (Fin p) (Fin p) ℝ) (H : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  quar Md (1 - Pu) (1 - Pv) (tang Pu Pv H) (quad Md Pu Pv H) (cubic Md Pu Pv H) (normal Pu Pv H)

section jets

/-! ### Bounds for every `H` -/

/-- The input data for a pseudoinverse of norm at most one. -/
structure In (m p : ℕ) where
  K : Matrix (Fin p) (Fin m) ℝ
  Pu : Matrix (Fin m) (Fin m) ℝ
  Pv : Matrix (Fin p) (Fin p) ℝ
  H : Matrix (Fin m) (Fin p) ℝ
  hK : ‖K‖ ≤ 1
  hu : IsProj Pu
  hv : IsProj Pv

lemma bo_all {ι : Type*} {h : ι → ℝ} {K : ι → Matrix (Fin p) (Fin m) ℝ}
    {Pu : ι → Matrix (Fin m) (Fin m) ℝ} {Pv : ι → Matrix (Fin p) (Fin p) ℝ}
    {H : ι → Matrix (Fin m) (Fin p) ℝ} (k : BO h 0 K) (pu : ∀ i, IsProj (Pu i))
    (pv : ∀ i, IsProj (Pv i)) (hH : BO h 1 H) :
    BO h 1 (fun i => tang (Pu i) (Pv i) (H i)) ∧ BO h 1 (fun i => normal (Pu i) (Pv i) (H i)) ∧
    BO h 2 (fun i => quad (K i) (Pu i) (Pv i) (H i)) ∧
    BO h 3 (fun i => cubic (K i) (Pu i) (Pv i) (H i)) ∧
    BO h 4 (fun i => quartic (K i) (Pu i) (Pv i) (H i)) := by
  have u : BO h 0 Pu := BO.of_opNorm zero_le_one fun i => (pu i).norm_le_one
  have v : BO h 0 Pv := BO.of_opNorm zero_le_one fun i => (pv i).norm_le_one
  have u' : BO h 0 fun i => 1 - Pu i := BO.of_opNorm zero_le_one fun i => (pu i).compl.norm_le_one
  have v' : BO h 0 fun i => 1 - Pv i := BO.of_opNorm zero_le_one fun i => (pv i).compl.norm_le_one
  have kt := k.transpose
  have t : BO h 1 fun i => tang (Pu i) (Pv i) (H i) :=
    ((u.mul hH rfl).add (hH.mul v rfl)).sub ((u.mul hH rfl).mul v rfl)
  have n : BO h 1 fun i => normal (Pu i) (Pv i) (H i) := (u'.mul hH rfl).mul v' rfl
  have r : BO h 2 fun i => quad (K i) (Pu i) (Pv i) (H i) :=
    (((kt.mul hH.transpose rfl).mul n rfl).add ((n.mul hH.transpose rfl).mul kt rfl)).add
      ((u'.mul ((hH.mul k rfl).mul hH rfl) rfl).mul v' rfl)
  have tt := t.transpose
  have rt := r.transpose
  have tk := t.mul k rfl
  have rk := r.mul k rfl
  have kt1 := k.mul t rfl
  have kr := k.mul r rfl
  have tkt := tk.mul t rfl
  have tkr := (tk.mul r rfl).add (rk.mul t rfl)
  have ktt := kt.mul tt rfl
  have ttk := tt.mul kt rfl
  have ktr := kt.mul rt rfl
  have rtk := rt.mul kt rfl
  have j : BO h 3 fun i => cubic (K i) (Pu i) (Pv i) (H i) :=
    ((((u'.mul (tkr.sub (tkt.mul kt1 rfl)) rfl).mul v' rfl).add
      (kt.mul ((rt.mul n rfl).sub (tt.mul r rfl)) rfl)).add
      (((n.mul rt rfl).sub (r.mul tt rfl)).mul kt rfl)).add ((ktt.mul n rfl).mul ttk rfl)
  have jt := j.transpose
  refine ⟨t, n, r, j, ?_⟩
  exact ((((u'.mul (((((tk.mul j rfl).add (rk.mul r rfl)).add ((j.mul k rfl).mul t rfl)).sub
      ((tkt.mul kr rfl).add (tkr.mul kt1 rfl))).add (tkt.mul (kt1.mul kt1 rfl) rfl)) rfl).mul
        v' rfl).add
      ((((kt.mul jt rfl).mul n rfl).sub (ktr.mul r rfl)).sub (ktt.mul j rfl))).add
      (((n.mul (jt.mul kt rfl) rfl).sub (r.mul rtk rfl)).sub (j.mul ttk rfl))).add
      (((ktt.mul n rfl).mul rtk rfl).add (((ktr.mul n rfl).sub (ktt.mul r rfl)).mul ttk rfl))

/-- The four terms are bounded by powers of `‖H‖_F`. -/
theorem jets_le (m p : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (K : Matrix (Fin p) (Fin m) ℝ)
    (Pu : Matrix (Fin m) (Fin m) ℝ) (Pv : Matrix (Fin p) (Fin p) ℝ) (H : Matrix (Fin m) (Fin p) ℝ),
    ‖K‖ ≤ 1 → IsProj Pu → IsProj Pv →
      fn (tang Pu Pv H) ≤ C * fn H ∧ fn (quad K Pu Pv H) ≤ C * fn H ^ 2 ∧
      fn (cubic K Pu Pv H) ≤ C * fn H ^ 3 ∧ fn (quartic K Pu Pv H) ≤ C * fn H ^ 4 := by
  have hH : BO (fun i : In m p => fn i.H) 1 fun i => i.H :=
    ⟨1, zero_le_one, fun i => by rw [pow_one, one_mul]⟩
  obtain ⟨⟨A, hA, h1⟩, -, ⟨B, hB, h2⟩, ⟨C, hC, h3⟩, ⟨D, hD, h4⟩⟩ :=
    bo_all (BO.of_opNorm zero_le_one fun i : In m p => i.hK) (fun i => i.hu) (fun i => i.hv) hH
  refine ⟨A + B + C + D, by positivity, fun K Pu Pv H hK hu hv => ?_⟩
  have hη := fn_nonneg H
  have l1 := h1 ⟨K, Pu, Pv, H, hK, hu, hv⟩
  have l2 := h2 ⟨K, Pu, Pv, H, hK, hu, hv⟩
  have l3 := h3 ⟨K, Pu, Pv, H, hK, hu, hv⟩
  have l4 := h4 ⟨K, Pu, Pv, H, hK, hu, hv⟩
  simp only [pow_one] at l1 l2 l3 l4
  refine ⟨l1.trans ?_, l2.trans ?_, l3.trans ?_, l4.trans ?_⟩ <;>
    refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-! ### The expansion for a small perturbation -/

/-- A truncation of a small perturbation, with a pseudoinverse of norm at most one. -/
structure Small (m p d : ℕ) where
  M : Matrix (Fin m) (Fin p) ℝ
  K : Matrix (Fin p) (Fin m) ℝ
  Pu : Matrix (Fin m) (Fin m) ℝ
  Pv : Matrix (Fin p) (Fin p) ℝ
  H : Matrix (Fin m) (Fin p) ℝ
  E : Matrix (Fin m) (Fin p) ℝ
  B : Matrix (Fin p) (Fin p) ℝ
  pinv : PInv d M K Pu Pv 1
  trunc : Trunc d M E H
  hB : (1 + K * (E - M)) * B = 1
  hB2 : ‖B‖ ≤ 2
  hH : fn H ≤ 1 / 4

/-- The fixed-point equation for `F = E - M`. -/
lemma Small.fix (i : Small m p d) :
    i.E - i.M = tang i.Pu i.Pv i.H
      + (1 - i.Pu) * ((i.E - i.M) * i.K * (i.E - i.M)
          - (i.E - i.M) * i.K * (i.E - i.M) * (i.K * (i.E - i.M))
          + (i.E - i.M) * i.K * (i.E - i.M) * (i.K * (i.E - i.M)) * i.B * (i.K * (i.E - i.M)))
        * (1 - i.Pv)
      + i.Kᵀ * (i.E - i.M)ᵀ * (i.H - (i.E - i.M))
      + (i.H - (i.E - i.M)) * ((i.E - i.M)ᵀ * i.Kᵀ)
      + i.Kᵀ * (i.E - i.M)ᵀ * (i.H - (i.E - i.M)) * ((i.E - i.M)ᵀ * i.Kᵀ) := by
  have h1 := i.pinv.first_identity i.trunc
  rw [i.pinv.normal_block i.trunc.rank i.hB] at h1
  have hN : i.M + i.H - i.E = i.H - (i.E - i.M) := by abel
  rw [hN] at h1
  have hB1 : i.B = 1 - i.K * (i.E - i.M) * i.B := by
    have := i.hB
    rw [Matrix.add_mul, Matrix.one_mul] at this
    exact eq_sub_of_add_eq this
  have h2 : (i.E - i.M) * i.B * (i.K * (i.E - i.M)) = (i.E - i.M) * i.K * (i.E - i.M)
          - (i.E - i.M) * i.K * (i.E - i.M) * (i.K * (i.E - i.M))
          + (i.E - i.M) * i.K * (i.E - i.M) * (i.K * (i.E - i.M)) * i.B * (i.K * (i.E - i.M)) := by
    generalize i.E - i.M = F at *
    generalize i.K = K at *
    generalize i.B = B at *
    have h3 : B = 1 - K * F + K * F * (K * F) * B := by
      have h4 : K * F * B = K * F * (1 - K * F * B) := by rw [← hB1]
      rw [h4] at hB1
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc] at hB1
      nth_rewrite 1 [hB1]
      abel
    nth_rewrite 1 [h3]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  rw [h2] at h1
  rw [sub_eq_iff_eq_add] at h1
  refine h1.trans ?_
  simp only [Matrix.mul_assoc]
  abel

/-- The fixed-point equation with one more substitution. -/
lemma Small.fix' (i : Small m p d) :
    i.E - i.M = tang i.Pu i.Pv i.H
      + (1 - i.Pu) * ((i.E - i.M) * i.K * (i.E - i.M)
          - (i.E - i.M) * i.K * (i.E - i.M) * (i.K * (i.E - i.M))
          + ((i.E - i.M) * i.K * (i.E - i.M) * (i.K * (i.E - i.M)) * (i.K * (i.E - i.M))
            - (i.E - i.M) * i.K * (i.E - i.M) * (i.K * (i.E - i.M)) * (i.K * (i.E - i.M)) * i.B
              * (i.K * (i.E - i.M))))
        * (1 - i.Pv)
      + i.Kᵀ * (i.E - i.M)ᵀ * (i.H - (i.E - i.M))
      + (i.H - (i.E - i.M)) * ((i.E - i.M)ᵀ * i.Kᵀ)
      + i.Kᵀ * (i.E - i.M)ᵀ * (i.H - (i.E - i.M)) * ((i.E - i.M)ᵀ * i.Kᵀ) := by
  have hB1 : i.B = 1 - i.K * (i.E - i.M) * i.B := by
    have := i.hB
    rw [Matrix.add_mul, Matrix.one_mul] at this
    exact eq_sub_of_add_eq this
  have e0 : (i.E - i.M) * i.K * (i.E - i.M) * (i.K * (i.E - i.M)) * i.B * (i.K * (i.E - i.M))
      = (i.E - i.M) * i.K * (i.E - i.M) * (i.K * (i.E - i.M)) * (i.K * (i.E - i.M))
        - (i.E - i.M) * i.K * (i.E - i.M) * (i.K * (i.E - i.M)) * (i.K * (i.E - i.M)) * i.B
          * (i.K * (i.E - i.M)) := by
    generalize i.E - i.M = F at *
    nth_rewrite 1 [hB1]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  have e1 := i.fix
  rwa [e0] at e1

/-- `M†` sees only the tangent part of `H`. -/
lemma PInv.quad_eq {M : Matrix (Fin m) (Fin p) ℝ} {Md : Matrix (Fin p) (Fin m) ℝ}
    {Pu : Matrix (Fin m) (Fin m) ℝ} {Pv : Matrix (Fin p) (Fin p) ℝ} {κ : ℝ}
    (h : PInv d M Md Pu Pv κ) (H : Matrix (Fin m) (Fin p) ℝ) :
    quad Md Pu Pv H = Mdᵀ * (tang Pu Pv H)ᵀ * normal Pu Pv H
      + normal Pu Pv H * ((tang Pu Pv H)ᵀ * Mdᵀ)
      + (1 - Pu) * (tang Pu Pv H * Md * tang Pu Pv H) * (1 - Pv) := by
  have a1 : Md * H = Md * tang Pu Pv H := by
    rw [tang_eq, Matrix.mul_sub, h.md_normal, sub_zero]
  have a2 : H * Md = tang Pu Pv H * Md := by
    rw [tang_eq, Matrix.sub_mul, h.normal_md, sub_zero]
  have a3 : Mdᵀ * Hᵀ = Mdᵀ * (tang Pu Pv H)ᵀ := by
    rw [← Matrix.transpose_mul, a2, Matrix.transpose_mul]
  have a4 : Hᵀ * Mdᵀ = (tang Pu Pv H)ᵀ * Mdᵀ := by
    rw [← Matrix.transpose_mul, a1, Matrix.transpose_mul]
  have b3 : H * Md * H = tang Pu Pv H * Md * tang Pu Pv H := by
    rw [a2, Matrix.mul_assoc, a1, Matrix.mul_assoc]
  rw [quad, b3, a3, Matrix.mul_assoc (normal Pu Pv H), a4]

/-- The remainder after the quartic term, for a small perturbation. -/
theorem small_rem (m p d : ℕ) : BO (fun i : Small m p d => fn i.H) 5 fun i =>
    i.E - i.M - tang i.Pu i.Pv i.H - quad i.K i.Pu i.Pv i.H - cubic i.K i.Pu i.Pv i.H
      - quartic i.K i.Pu i.Pv i.H := by
  set h : Small m p d → ℝ := fun i => fn i.H with hhdef
  have hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1 := fun i => ⟨fn_nonneg _, i.hH.trans (by norm_num)⟩
  have k : BO h 0 fun i : Small m p d => i.K := BO.of_opNorm zero_le_one fun i => i.pinv.bd
  have b : BO h 0 fun i : Small m p d => i.B := BO.of_opNorm zero_le_two fun i => i.hB2
  have hH : BO h 1 fun i : Small m p d => i.H :=
    ⟨1, zero_le_one, fun i => by rw [pow_one, one_mul]⟩
  have u' : BO h 0 fun i : Small m p d => 1 - i.Pu :=
    BO.of_opNorm zero_le_one fun i => i.pinv.pu.compl.norm_le_one
  have v' : BO h 0 fun i : Small m p d => 1 - i.Pv :=
    BO.of_opNorm zero_le_one fun i => i.pinv.pv.compl.norm_le_one
  have kt := k.transpose
  obtain ⟨t, n, r, -, -⟩ := bo_all k (fun i : Small m p d => i.pinv.pu) (fun i => i.pinv.pv) hH
  have f1 : BO h 1 fun i : Small m p d => i.E - i.M :=
    ⟨2, zero_le_two, fun i => by rw [pow_one]; exact i.trunc.err_le⟩
  have kf := k.mul f1 rfl
  have fkf := (f1.mul k rfl).mul f1 rfl
  -- order three
  have s3 : E3 h (fun i : Small m p d => i.E - i.M) (fun i => tang i.Pu i.Pv i.H)
      (fun i => quad i.K i.Pu i.Pv i.H) :=
    ⟨t, r, ⟨160, by norm_num, fun i => by
      have := i.pinv.second_order i.trunc
      rwa [one_pow, mul_one] at this⟩⟩
  have en : ∀ i : Small m p d, i.H - tang i.Pu i.Pv i.H = normal i.Pu i.Pv i.H := fun i => by
    rw [tang_eq]; abel
  have hrem4 := ((fkf.mul kf rfl).mul b rfl).mul kf rfl
  have x3 := (s3.rc k).mul hh s3
  have y3 := s3.tr.lc kt
  have y3' := s3.tr.rc kt
  have n3 := (E3.lin hH).sub s3
  have w3 := y3.mul hh n3
  have s4 := ((((E4.lin t).add (((((x3.sub ((x3.toE3 hh).mul hh (s3.lc k))).add
    (E4.small hrem4)).lc u').rc v'))).add w3).add (n3.mul hh y3')).add ((w3.toE3 hh).mul hh y3')
  have s4' : E4 h (fun i : Small m p d => i.E - i.M) (fun i => tang i.Pu i.Pv i.H)
      (fun i => quad i.K i.Pu i.Pv i.H) (fun i => cubic i.K i.Pu i.Pv i.H) := by
    convert s4 using 1
    · funext i; exact i.fix
    · funext i; simp
    · funext i
      rw [i.pinv.quad_eq]
      simp only [en, sub_zero, Matrix.zero_mul, add_zero, zero_add]
      abel
    · funext i
      simp only [cubic, cub, en, zero_sub, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.mul_assoc]
      abel
  -- order four
  have hrem5 := (((fkf.mul kf rfl).mul kf rfl).mul b rfl).mul kf rfl
  have x4 := (s4'.rc k).mul hh s4'
  have z4 := (x4.toE4 hh).mul hh (s4'.lc k)
  have z4' := (z4.toE4 hh).mul hh (s4'.lc k)
  have y4 := s4'.tr.lc kt
  have y4' := s4'.tr.rc kt
  have n4 := (E4.lin hH).sub s4'
  have w4 := y4.mul hh n4
  have s5 := ((((E5.lin t).add (((((x4.sub z4).add (z4'.sub (E5.small hrem5))).lc u').rc
    v'))).add w4).add (n4.mul hh y4')).add ((w4.toE4 hh).mul hh y4')
  have s5' : E5 h (fun i : Small m p d => i.E - i.M) (fun i => tang i.Pu i.Pv i.H)
      (fun i => quad i.K i.Pu i.Pv i.H) (fun i => cubic i.K i.Pu i.Pv i.H)
      (fun i => quartic i.K i.Pu i.Pv i.H) := by
    convert s5 using 1
    · funext i
      refine i.fix'.trans ?_
      congr 5
    · funext i; simp
    · funext i
      rw [i.pinv.quad_eq]
      simp only [en, sub_zero, Matrix.zero_mul, add_zero, zero_add]
      abel
    · funext i
      simp only [cubic, cub, en, zero_sub, Matrix.zero_mul, add_zero, sub_zero,
        zero_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.mul_assoc]
      abel
    · funext i
      simp only [quartic, quar, en, zero_sub, Matrix.zero_mul, add_zero, sub_zero,
        zero_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.mul_assoc]
      abel
  exact s5'.r

/-- **Lemma C.1**, the expansion to fourth order for `‖M†‖ ≤ 1` and `‖H‖_F ≤ 1/4`. -/
theorem expansion_four (m p d : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (M : Matrix (Fin m) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin m) ℝ) (Pu : Matrix (Fin m) (Fin m) ℝ) (Pv : Matrix (Fin p) (Fin p) ℝ)
    (H E : Matrix (Fin m) (Fin p) ℝ), PInv d M K Pu Pv 1 → Trunc d M E H → fn H ≤ 1 / 4 →
      fn (E - M - tang Pu Pv H - quad K Pu Pv H - cubic K Pu Pv H - quartic K Pu Pv H)
        ≤ C * fn H ^ 5 := by
  obtain ⟨C, hC, h⟩ := small_rem m p d
  refine ⟨C, hC, fun M K Pu Pv H E hp ht hH => ?_⟩
  have hA : ‖K * (E - M)‖ ≤ 1 / 2 := by
    calc ‖K * (E - M)‖ ≤ ‖K‖ * ‖E - M‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * (2 * fn H) :=
          mul_le_mul hp.bd ((opNorm_le_fn _).trans ht.err_le) (norm_nonneg _) zero_le_one
      _ ≤ 1 / 2 := by linarith
  obtain ⟨B, hB, hB2⟩ := exists_inv_one_add hA
  exact h ⟨M, K, Pu, Pv, H, E, B, hp, ht, hB, hB2, hH⟩

end jets

end JepaIsotropy
