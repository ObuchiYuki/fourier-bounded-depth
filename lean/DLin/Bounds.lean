import DLin.Group

/-!
# Lemma G: `supp(M_g) · rank(M_g)^{d-1} ≤ 2^d · ∏ (wires of each layer)`

For a group `g` in which every layer has a live class `(a_t, b_t)` we bound
* `rank M_g ≤ #(nodes of layer t in class g_t)` for every `t`;
* `supp M_g ≤ #paths ≤ c_k · 2^{b_k+1} · ∏_t 2^{a_t+1}` (pattern matrices over `ℕ`);
* `c_t · 2^{a_t} ≤ (wires into layer t)`, `c_k · 2^{b_k} ≤ (wires of last)`.
If some layer has the class `none` (a degree is zero) the group contributes the zero matrix.
-/

namespace DLin

set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open Matrix

/-! ## Pattern matrices -/

/-- The `0/1` pattern of a matrix, over `ℕ`. -/
def pat {R C K : Type*} [Zero K] (A : Matrix R C K) : Matrix R C ℕ :=
  Matrix.of fun x y ↦ if A x y ≠ 0 then 1 else 0

/-- `P` dominates the support of `A`. -/
def Dom {R C K : Type*} [Zero K] (A : Matrix R C K) (P : Matrix R C ℕ) : Prop :=
  ∀ x y, A x y ≠ 0 → 1 ≤ P x y

lemma dom_pat {R C K : Type*} [Zero K] (A : Matrix R C K) : Dom A (pat A) := by
  intro x y h; simp [pat, h]

lemma Dom.mul {R Z C K : Type*} [Fintype Z] [Field K] {A : Matrix R Z K} {A' : Matrix Z C K}
    {P : Matrix R Z ℕ} {P' : Matrix Z C ℕ} (h : Dom A P) (h' : Dom A' P') :
    Dom (A * A') (P * P') := by
  intro x y hxy
  rw [Matrix.mul_apply] at hxy
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
  have h1 := h x z (left_ne_zero_of_mul hz)
  have h2 := h' z y (right_ne_zero_of_mul hz)
  rw [Matrix.mul_apply]
  calc 1 ≤ P x z * P' z y := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    _ ≤ _ := Finset.single_le_sum (f := fun z ↦ P x z * P' z y) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ z)

lemma supp_le_of_dom {R C K : Type*} [Fintype R] [Fintype C] [Zero K] {A : Matrix R C K}
    {P : Matrix R C ℕ} (h : Dom A P) : supp A ≤ ∑ x, ∑ y, P x y := by
  unfold supp
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs with hy
  · exact h x y hy
  · exact Nat.zero_le _

lemma pat_row_sum {R C K : Type*} [Fintype C] [Zero K] (A : Matrix R C K) (x : R) :
    ∑ y, pat A x y = (Finset.univ.filter fun y ↦ A x y ≠ 0).card := by
  rw [Finset.card_filter]; rfl

lemma pat_col_sum {R C K : Type*} [Fintype R] [Zero K] (A : Matrix R C K) (y : C) :
    ∑ x, pat A x y = (Finset.univ.filter fun x ↦ A x y ≠ 0).card := by
  rw [Finset.card_filter]; rfl

namespace LCirc

variable {K : Type} [Field K] {I O : Type} [Fintype I] [Fintype O] {k m : ℕ}
variable (C : LCirc K I O k m)

/-! ## Rank -/

/-- Number of nodes of layer `t` in class `a`. -/
def cnt (t : ℕ) (a : C.Cls) : ℕ := (Finset.univ.filter fun j ↦ C.cls t j = a).card

lemma rank_sel (t : ℕ) (a : C.Cls) : (C.sel K t a).rank = C.cnt t a := by
  unfold sel cnt
  rw [Matrix.rank_diagonal, Fintype.card_subtype]
  congr 1; ext j; simp

lemma rank_lowG_le_cnt : ∀ (t : ℕ) (g : Fin (t+1) → C.Cls),
    (C.lowG t g).rank ≤ C.cnt t (g (Fin.last t))
  | 0, g => (Matrix.rank_mul_le_left _ _).trans (C.rank_sel 0 _).le
  | t + 1, g => (Matrix.rank_mul_le_left _ _).trans (C.rank_sel _ _).le

lemma rank_lowG_succ (t : ℕ) (g : Fin (t+2) → C.Cls) :
    (C.lowG (t+1) g).rank ≤ (C.lowG t (Fin.init g)).rank :=
  (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_right _ _)

/-- `∏_{s ≤ t} cnt s (g s)`. -/
def prodC : (t : ℕ) → (Fin (t+1) → C.Cls) → ℕ
  | 0, g => C.cnt 0 (g 0)
  | t + 1, g => C.cnt (t+1) (g (Fin.last _)) * prodC t (Fin.init g)

lemma rank_pow_le : ∀ (t : ℕ) (g : Fin (t+1) → C.Cls), (C.lowG t g).rank ^ (t+1) ≤ C.prodC t g
  | 0, g => by simpa [prodC] using C.rank_lowG_le_cnt 0 g
  | t + 1, g => by
    rw [pow_succ', prodC]
    exact Nat.mul_le_mul (C.rank_lowG_le_cnt (t+1) g)
      ((Nat.pow_le_pow_left (C.rank_lowG_succ t g) _).trans (rank_pow_le t (Fin.init g)))

end LCirc
end
end DLin
