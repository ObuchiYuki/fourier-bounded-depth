import DLin.Spectral

/-!
# Depth-2 linear circuits (Proposition S, corollary S1)

A layered depth-2 linear circuit for a matrix `A` is a factorization `A = U * V`; its number of
wires is `supp U + supp V`. For the character table of a finite abelian group of order `N`
(over any field where `G` is admissible) every such circuit has at least
`2 · N^{(1+√2)/2}` wires.
-/

namespace DLin

open OAI.LinearAlgebra.FiniteFourier

noncomputable section
open scoped Classical

variable {K : Type} [Field K]

lemma supp_vecMulVec {R C : Type} [Fintype R] [Fintype C] (a : R → K) (b : C → K) :
    supp (Matrix.vecMulVec a b) =
      (Finset.univ.filter fun r ↦ a r ≠ 0).card * (Finset.univ.filter fun c ↦ b c ≠ 0).card := by
  unfold supp
  rw [Finset.card_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases ha : a r = 0
  · simp [Matrix.vecMulVec_apply, ha]
  · simp [Matrix.vecMulVec_apply, ha]

/-- The `k`-th rank-one term of a product `U * V`. -/
def outer {R C : Type} {m : ℕ} (U : Matrix R (Fin m) K) (V : Matrix (Fin m) C K) (k : Fin m) :
    Matrix R C K := Matrix.vecMulVec (fun i ↦ U i k) (V k)

lemma outer_rank_le {R C : Type} [Fintype R] [Fintype C] {m : ℕ} (U : Matrix R (Fin m) K)
    (V : Matrix (Fin m) C K) (k : Fin m) : ((outer U V k).rank : ℝ) ≤ 1 := by
  exact_mod_cast Matrix.rank_vecMulVec_le (fun i ↦ U i k) (V k)

lemma outer_supp {R C : Type} [Fintype R] [Fintype C] {m : ℕ} (U : Matrix R (Fin m) K)
    (V : Matrix (Fin m) C K) (k : Fin m) : (supp (outer U V k) : ℝ) =
      ((Finset.univ.filter fun i ↦ U i k ≠ 0).card : ℝ) * (Finset.univ.filter fun j ↦ V k j ≠ 0).card := by
  unfold outer; rw [supp_vecMulVec]; push_cast; rfl

lemma outer_sum {R C : Type} [Fintype R] [Fintype C] {m : ℕ} (U : Matrix R (Fin m) K)
    (V : Matrix (Fin m) C K) : ∑ k ∈ Finset.univ, outer U V k = U * V := by
  ext i j
  simp [outer, Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]

/-- AM–GM in the form used for wires: `√(αβ) ≤ (α+β)/2`. -/
lemma sqrt_mul_le_half (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x * y) ^ ((1:ℝ)/2) ≤ (x + y) / 2 := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [sq_nonneg (x - y)]

lemma half_exponent : (1 + Real.sqrt 2 / 2) / (Real.sqrt 2 / 2 + Real.sqrt 2 / 2) =
    (1 + Real.sqrt 2) / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  field_simp
  nlinarith [h2]

/-- **Corollary S1.** Every layered depth-2 linear circuit `U * V` computing the character table
has at least `2 · N^{(1+√2)/2}` wires. -/
theorem depth2_lower {G : Type} [AddCommGroup G] [Fintype G] {F : Type} [Field F]
    (h : Admissible G F) {m : ℕ} (U : Matrix (Character G F) (Fin m) F) (V : Matrix (Fin m) G F)
    (hUV : U * V = fourierMatrix G F) :
    2 * (Fintype.card G : ℝ) ^ ((1 + Real.sqrt 2) / 2) ≤ (supp U + supp V : ℕ) := by
  set s : ℝ := Real.sqrt 2 / 2
  have hs : 0 < s := by positivity
  have hu : s^2 + s^2 = 1 := by
    have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [s]; nlinarith
  have hS := splus h Finset.univ (outer U V) ((outer_sum U V).trans hUV) hs hs hu
  have hθ : s / (s + s) = 1/2 := by field_simp; ring
  rw [hθ, half_exponent] at hS
  let α : Fin m → ℕ := fun k ↦ (Finset.univ.filter fun i ↦ U i k ≠ 0).card
  let β : Fin m → ℕ := fun k ↦ (Finset.univ.filter fun j ↦ V k j ≠ 0).card
  have hterm : ∀ k, (supp (outer U V k) : ℝ) ^ ((1:ℝ)/2) * ((outer U V k).rank : ℝ) ^ ((1:ℝ)/2) ≤
      ((α k : ℝ) + β k) / 2 := by
    intro k
    have hr' : ((outer U V k).rank : ℝ) ^ ((1:ℝ)/2) ≤ 1 :=
      Real.rpow_le_one (by positivity) (outer_rank_le U V k) (by norm_num)
    have hsp : (supp (outer U V k) : ℝ) = (α k : ℝ) * β k := outer_supp U V k
    calc _ ≤ (supp (outer U V k) : ℝ) ^ ((1:ℝ)/2) * 1 :=
          mul_le_mul_of_nonneg_left hr' (by positivity)
      _ = ((α k : ℝ) * β k) ^ ((1:ℝ)/2) := by rw [mul_one, hsp]
      _ ≤ _ := sqrt_mul_le_half _ _ (by positivity) (by positivity)
  have hU : supp U = ∑ k, α k := by
    unfold supp; simp only [α, Finset.card_filter]
    exact Finset.sum_comm
  have hV : supp V = ∑ k, β k := rfl
  have := hS.trans (Finset.sum_le_sum fun k _ ↦ hterm k)
  rw [← Finset.sum_div] at this
  rw [hU, hV, ← Finset.sum_add_distrib]
  push_cast
  linarith

end
end DLin
