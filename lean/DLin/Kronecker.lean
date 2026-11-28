import DLin.Circuit

/-! The layerwise Kronecker square of a circuit preserves its depth. -/

namespace DLin

noncomputable section
open scoped Classical Kronecker

private lemma supp_reindex {R C R' C' K : Type*}
    [Fintype R] [Fintype C] [Fintype R'] [Fintype C'] [Zero K]
    (e : R ≃ R') (f : C ≃ C') (A : Matrix R C K) :
    supp (Matrix.reindex e f A) = supp A := by
  unfold supp
  refine Fintype.sum_equiv e.symm _ _ fun r ↦ ?_
  refine Finset.card_bij (fun c _ ↦ f.symm c) ?_ ?_ ?_
  · intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩
  · intro c _ c' _ h
    exact f.symm.injective h
  · intro c hc
    refine ⟨f c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, f.symm_apply_apply c⟩
    simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      using (Finset.mem_filter.mp hc).2

private lemma supp_kronecker {R C R' C' K : Type*}
    [Fintype R] [Fintype C] [Fintype R'] [Fintype C'] [Field K]
    (A : Matrix R C K) (B : Matrix R' C' K) :
    supp (A ⊗ₖ B) = supp A * supp B := by
  simp only [supp, Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  refine Finset.sum_congr rfl fun r' _ ↦ ?_
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  by_cases hA : A r c = 0 <;> by_cases hB : B r' c' = 0 <;>
    simp [hA, hB]

namespace LCirc

variable {K I O O' : Type} [Field K] {k m : ℕ}

/-- Square every layer by the Kronecker product, allowing the outputs to be reindexed by `e`. -/
def kroneckerSquare (C : LCirc K I O k m) (e : O × O ≃ O') :
    LCirc K (I × I) O' k (m * m) where
  first := Matrix.reindex finProdFinEquiv (Equiv.refl _) (C.first ⊗ₖ C.first)
  mid t := Matrix.reindex finProdFinEquiv finProdFinEquiv (C.mid t ⊗ₖ C.mid t)
  last := Matrix.reindex e finProdFinEquiv (C.last ⊗ₖ C.last)

private lemma low_kroneckerSquare (C : LCirc K I O k m) (e : O × O ≃ O') (t : ℕ) :
    (C.kroneckerSquare e).low t =
      Matrix.reindex finProdFinEquiv (Equiv.refl _) (C.low t ⊗ₖ C.low t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [low, low, ih]
    simp only [kroneckerSquare, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.mul_kronecker_mul]

lemma matrix_kroneckerSquare (C : LCirc K I O k m) (e : O × O ≃ O') :
    (C.kroneckerSquare e).matrix =
      Matrix.reindex e (Equiv.refl _) (C.matrix ⊗ₖ C.matrix) := by
  rw [matrix, low_kroneckerSquare]
  simp only [kroneckerSquare, matrix, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.mul_kronecker_mul]

variable [Fintype I] [Fintype O] [Fintype O']

lemma suppProd_kroneckerSquare (C : LCirc K I O k m) (e : O × O ≃ O') :
    (C.kroneckerSquare e).suppProd = C.suppProd ^ 2 := by
  simp only [suppProd, kroneckerSquare, supp_reindex, supp_kronecker, Finset.prod_mul_distrib]
  ring

lemma wires_kroneckerSquare_le (C : LCirc K I O k m) (e : O × O ≃ O') :
    (C.kroneckerSquare e).wires ≤ C.wires ^ 2 := by
  simp only [wires, kroneckerSquare, supp_reindex, supp_kronecker]
  let f : ℕ → ℕ := fun i ↦ supp (C.mid i)
  change supp C.first * supp C.first + (∑ i ∈ Finset.range k, f i * f i) +
    supp C.last * supp C.last ≤ (supp C.first + (∑ i ∈ Finset.range k, f i) + supp C.last) ^ 2
  have hmid : ∑ i ∈ Finset.range k, f i * f i ≤
      (∑ i ∈ Finset.range k, f i) * (∑ i ∈ Finset.range k, f i) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦
      Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
  nlinarith [Nat.zero_le (supp C.first), Nat.zero_le (∑ i ∈ Finset.range k, f i),
    Nat.zero_le (supp C.last)]

end LCirc
end
end DLin
