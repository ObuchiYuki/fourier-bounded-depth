import DLin.Basic

/-!
# Layered linear circuits and the grouping by degree classes

A layered linear circuit with `k + 2` layers of wires (depth `d = k + 2`) from inputs `I` to
outputs `O` is a factorization `last * mid (k-1) * ⋯ * mid 0 * first`, all intermediate node
layers being `Fin m` (padding with isolated nodes costs no wires). The number of wires is the
total number of nonzero entries.

Intermediate node layers are numbered `0, …, k`: layer `t` receives the wires of `first`
(`t = 0`) or `mid (t-1)`, and sends the wires of `mid t` (`t < k`) or `last` (`t = k`).
Each node gets the class `(⌊log₂ indeg⌋, ⌊log₂ outdeg⌋)`, or `none` if a degree is zero.
-/

namespace DLin

set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open Matrix

/-- A layered linear circuit with `k + 2` layers of wires and intermediate width `m`. -/
structure LCirc (K I O : Type) (k m : ℕ) where
  first : Matrix (Fin m) I K
  mid : ℕ → Matrix (Fin m) (Fin m) K
  last : Matrix O (Fin m) K

namespace LCirc

variable {K : Type} [Field K] {I O : Type} [Fintype I] [Fintype O] {k m : ℕ}
variable (C : LCirc K I O k m)

/-- `mid (t-1) * ⋯ * mid 0 * first`. -/
def low : ℕ → Matrix (Fin m) I K
  | 0 => C.first
  | t + 1 => C.mid t * low t

/-- The matrix computed by the circuit. -/
def matrix : Matrix O I K := C.last * C.low k

/-- Number of wires. -/
def wires : ℕ := supp C.first + ∑ i ∈ Finset.range k, supp (C.mid i) + supp C.last

/-- Product of the numbers of wires of the layers. -/
def suppProd : ℕ := supp C.first * (∏ i ∈ Finset.range k, supp (C.mid i)) * supp C.last

/-- In-degree of node `j` of layer `t`. -/
def indeg : ℕ → Fin m → ℕ
  | 0, j => (Finset.univ.filter fun y ↦ C.first j y ≠ 0).card
  | t + 1, j => (Finset.univ.filter fun y ↦ C.mid t j y ≠ 0).card

/-- Out-degree of node `j` of layer `t`. -/
def outdeg (t : ℕ) (j : Fin m) : ℕ :=
  if t = k then (Finset.univ.filter fun x ↦ C.last x j ≠ 0).card
  else (Finset.univ.filter fun x ↦ C.mid t x j ≠ 0).card

/-- Wires entering layer `t`. -/
def Sin : ℕ → ℕ
  | 0 => supp C.first
  | t + 1 => supp (C.mid t)

/-- Wires leaving layer `t`. -/
def Sout (t : ℕ) : ℕ := if t = k then supp C.last else supp (C.mid t)

lemma sum_indeg (t : ℕ) : ∑ j, C.indeg t j = C.Sin t := by
  cases t <;> rfl

lemma col_sum {R : Type} [Fintype R] (A : Matrix R (Fin m) K) :
    ∑ j, (Finset.univ.filter fun x ↦ A x j ≠ 0).card = supp A := by
  unfold supp
  simp only [Finset.card_filter]
  exact Finset.sum_comm

lemma sum_outdeg (t : ℕ) : ∑ j, C.outdeg t j = C.Sout t := by
  unfold outdeg Sout
  split_ifs <;> exact col_sum _

lemma Sin_le_wires {t : ℕ} (ht : t ≤ k) : C.Sin t ≤ C.wires := by
  unfold wires
  cases t with
  | zero => simp only [Sin]; omega
  | succ t =>
    simp only [Sin]
    have : supp (C.mid t) ≤ ∑ i ∈ Finset.range k, supp (C.mid i) :=
      Finset.single_le_sum (f := fun i ↦ supp (C.mid i)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega : t < k))
    omega

lemma Sout_le_wires {t : ℕ} (ht : t ≤ k) : C.Sout t ≤ C.wires := by
  unfold wires Sout
  split_ifs with h
  · omega
  · have : supp (C.mid t) ≤ ∑ i ∈ Finset.range k, supp (C.mid i) :=
      Finset.single_le_sum (f := fun i ↦ supp (C.mid i)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega : t < k))
    omega

lemma indeg_le_Sin (t : ℕ) (j : Fin m) : C.indeg t j ≤ C.Sin t := by
  rw [← sum_indeg]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

lemma outdeg_le_Sout (t : ℕ) (j : Fin m) : C.outdeg t j ≤ C.Sout t := by
  rw [← sum_outdeg]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-! ## Classes -/

/-- Number of classes per degree: `⌊log₂ wires⌋ + 1`. -/
def B : ℕ := Nat.log 2 C.wires + 1

/-- Truncation into `Fin B`. -/
def toB (n : ℕ) : Fin C.B := ⟨min n (C.B - 1), by unfold B; omega⟩

/-- The class of node `j` in layer `t`. -/
def cls (t : ℕ) (j : Fin m) : Option (Fin C.B × Fin C.B) :=
  if 0 < C.indeg t j ∧ 0 < C.outdeg t j then
    some (C.toB (Nat.log 2 (C.indeg t j)), C.toB (Nat.log 2 (C.outdeg t j)))
  else none

lemma toB_log {n : ℕ} (hn : n ≤ C.wires) : (C.toB (Nat.log 2 n)).val = Nat.log 2 n := by
  have := Nat.log_mono_right (b := 2) hn
  simp only [toB, B]; omega

/-- Degree bounds for a node of class `(a, b)` in a layer `t ≤ k`. -/
lemma cls_some {t : ℕ} (ht : t ≤ k) {j : Fin m} {a b : Fin C.B} (h : C.cls t j = some (a, b)) :
    2 ^ a.val ≤ C.indeg t j ∧ C.indeg t j < 2 ^ (a.val + 1) ∧
      2 ^ b.val ≤ C.outdeg t j ∧ C.outdeg t j < 2 ^ (b.val + 1) := by
  unfold cls at h
  split_ifs at h with hpos
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [C.toB_log ((C.indeg_le_Sin t j).trans (C.Sin_le_wires ht)),
    C.toB_log ((C.outdeg_le_Sout t j).trans (C.Sout_le_wires ht))]
  exact ⟨Nat.pow_log_le_self 2 hpos.1.ne', Nat.lt_pow_succ_log_self (by norm_num) _,
    Nat.pow_log_le_self 2 hpos.2.ne', Nat.lt_pow_succ_log_self (by norm_num) _⟩

lemma cls_none {t : ℕ} {j : Fin m} (h : C.cls t j = none) :
    C.indeg t j = 0 ∨ C.outdeg t j = 0 := by
  unfold cls at h
  split_ifs at h with hpos
  omega

end LCirc
end
end DLin
