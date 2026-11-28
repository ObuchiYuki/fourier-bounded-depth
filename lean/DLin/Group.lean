import DLin.Circuit

/-!
# The grouped decomposition `C.matrix = ∑ g, C.last * C.lowG k g`

A group `g : Fin (t+1) → Option (Fin B × Fin B)` prescribes a class for each node layer
`0, …, t`; `lowG t g` keeps only the paths through nodes of the prescribed classes.
-/

namespace DLin

set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open Matrix

namespace LCirc

variable {K : Type} [Field K] {I O : Type} [Fintype I] [Fintype O] {k m : ℕ}
variable (C : LCirc K I O k m)

/-- The type of classes. -/
abbrev Cls := Option (Fin C.B × Fin C.B)

/-- Selection of the nodes of class `a` in layer `t`, over a semiring `R`. -/
def sel (R : Type) [Semiring R] (t : ℕ) (a : C.Cls) : Matrix (Fin m) (Fin m) R :=
  diagonal fun j ↦ if C.cls t j = a then 1 else 0

lemma sum_sel (R : Type) [Semiring R] (t : ℕ) : ∑ a, C.sel R t a = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij; simp [sel, Matrix.diagonal_apply_eq, Finset.sum_ite_eq]
  · simp [sel, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Paths through the prescribed classes of layers `0, …, t`. -/
def lowG : (t : ℕ) → (Fin (t+1) → C.Cls) → Matrix (Fin m) I K
  | 0, g => C.sel K 0 (g 0) * C.first
  | t + 1, g => C.sel K (t+1) (g (Fin.last _)) * (C.mid t * lowG t (Fin.init g))

theorem sum_lowG : ∀ t, ∑ g, C.lowG t g = C.low t
  | 0 => by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) C.Cls) (C.lowG 0) (fun a ↦ C.sel K 0 a * C.first)
      (fun _ ↦ rfl), ← Matrix.sum_mul, C.sum_sel, Matrix.one_mul]; rfl
  | t + 1 => by
    rw [← (Fin.snocEquiv fun _ ↦ C.Cls).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, lowG, Fin.snoc_last, Fin.init_snoc]
    simp only [← Matrix.mul_sum, ← Matrix.sum_mul, sum_lowG t, C.sum_sel, Matrix.one_mul]
    rfl

theorem matrix_eq_sum : C.matrix = ∑ g, C.last * C.lowG k g := by
  rw [← Matrix.mul_sum, C.sum_lowG]; rfl

end LCirc
end
end DLin
