import Mathlib

/-! Basic notions: number of nonzero entries of a matrix. -/

namespace DLin

noncomputable section
open scoped Classical

/-- Number of nonzero entries (= number of wires of a one-layer linear circuit). -/
def supp {R C K : Type*} [Fintype R] [Fintype C] [Zero K] (M : Matrix R C K) : ℕ :=
  ∑ r, (Finset.univ.filter fun c ↦ M r c ≠ 0).card

end
end DLin
