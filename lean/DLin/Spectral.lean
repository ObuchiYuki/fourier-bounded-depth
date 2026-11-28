import DLin.Basic
import OAI.LinearAlgebra.FiniteFourier.CharacterSaturation
import OAI.LinearAlgebra.FiniteFourier.RadialPlaneLaws
import OAI.LinearAlgebra.FiniteFourier.RectangleWidth
import OAI.LinearAlgebra.FiniteFourier.PhaseRegroup
import OAI.LinearAlgebra.FiniteFourier.PhaseValueLaws
import OAI.LinearAlgebra.SpectralBooks.EveryField
import OAI.LinearAlgebra.FiniteFourier.Transfer

/-!
# The support–rank inequality (S+)

If the character table `F_G` is a finite sum `∑ g, M g` of arbitrary matrices, then for every
`s, c > 0` with `c² + s² = 1`,

  `N^{(1+s)/(c+s)} ≤ ∑ g, |supp M g|^{s/(c+s)} · (rank M g)^{c/(c+s)}`.

With `θ = s/(c+s)` the exponent is `θ + √(1 - 2θ + 2θ²)`.
All spectral facts are taken from OpenAI's library (`OAI.LinearAlgebra.FiniteFourier`).
-/

namespace DLin

open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor

noncomputable section
open scoped Classical

/-- A spectral plane with the Fourier laws exists over every field. -/
theorem exists_plane (F : Type) [Field F] :
    ∃ P : SpectralPlacementPrices F Plane, FourierPlaneLaws P := by
  obtain ⟨P, hP⟩ := matrix_spectral_plane F
  exact ⟨tangentPlane P, tangentPlane_fourierPlaneLaws P hP⟩

section
variable {K : Type} [Field K]

/-- The rectangle value is subadditive over finite sums of matrices (F, eq. (2.2)). -/
theorem value_sum_le (P : SpectralPlacementPrices K Plane) (hP : FourierPlaneLaws P)
    {s c : ℝ} (hs : 0 < s) (hc : 0 < c) {R C : Type} [Fintype R] [Fintype C]
    {ι : Type*} (t : Finset ι) (M : ι → Matrix R C K) :
    rectangleValue (fourierPhasePrice P) (∑ g ∈ t, M g) s c ≤
      ∑ g ∈ t, rectangleValue (fourierPhasePrice P) (M g) s c := by
  have hnorm : P.price (Raw.diagonal (Fin 4) K (Fin 2)) (rectangleSites (2*s) (2*c)) = 2*(c+s) := by
    rw [rectangle_diagonal_price P hP.flat (by positivity) (by positivity)]; ring
  obtain ⟨φ, hφ⟩ := exists_rectangle_point P hs hc hnorm
  have key : ∀ A : Matrix R C K,
      rectangleValue (fourierPhasePrice P) A s c = phasePointValue φ A := fun A ↦ (hφ R C A).symm
  simp only [key]
  exact Finset.le_sum_of_subadditive (phasePointValue φ) (phasePointValue_zero φ).le
    (phasePointValue_add_le φ) t M

lemma supp_pos {R C : Type} [Fintype R] [Fintype C] {M : Matrix R C K} (hM : M ≠ 0) :
    0 < supp M := by
  obtain ⟨r, c, h⟩ : ∃ r c, M r c ≠ 0 := by
    by_contra! h; exact hM (Matrix.ext h)
  unfold supp
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))
  exact Finset.card_pos.mpr ⟨c, by simp [h]⟩

/-- One matrix: the rectangle value is at most `supp^θ · rank^{1-θ}`, `θ = s/(c+s)`. -/
theorem value_le_supp_rank (P : SpectralPlacementPrices K Plane) (hP : FourierPlaneLaws P)
    {s c : ℝ} (hs : 0 < s) (hc : 0 < c) {R C : Type} [Fintype R] [Fintype C]
    (M : Matrix R C K) :
    rectangleValue (fourierPhasePrice P) M s c ≤
      (supp M : ℝ) ^ (s/(c+s)) * (M.rank : ℝ) ^ (c/(c+s)) := by
  by_cases hM : M = 0
  · rw [rectangleValue, ite_eq_left hM]; positivity
  have hsp : (0 : ℝ) < supp M := by exact_mod_cast supp_pos hM
  have hrk : (0 : ℝ) < M.rank := by exact_mod_cast rank_pos_of_matrix_ne_zero hM
  have hb := rectangleValue_support_bound (P := fourierPhasePrice P) (M := M)
    (m := Real.logb 2 M.rank) (logSupport := Real.logb 2 (supp M)) hM hs hc
    (fun x y ↦ (hP.sublinear (phaseRaw M)).add_le x y)
    (le_of_eq (fourierPhasePrice_height_zero P M (by positivity)))
    (by rw [fourierPhasePrice_width_zero P M (by positivity)]; rfl)
  have hV : 0 < rectangleValue (fourierPhasePrice P) M s c := by
    rw [rectangleValue, ite_eq_right hM]; positivity
  have hcs : 0 < c + s := by linarith
  have hlog : Real.logb 2 (rectangleValue (fourierPhasePrice P) M s c) ≤
      s/(c+s) * Real.logb 2 (supp M) + c/(c+s) * Real.logb 2 M.rank := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hcs]
    nlinarith
  calc rectangleValue (fourierPhasePrice P) M s c
      = (2:ℝ) ^ Real.logb 2 (rectangleValue (fourierPhasePrice P) M s c) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hV).symm
    _ ≤ (2:ℝ) ^ (s/(c+s) * Real.logb 2 (supp M) + c/(c+s) * Real.logb 2 M.rank) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
    _ = (supp M : ℝ) ^ (s/(c+s)) * (M.rank : ℝ) ^ (c/(c+s)) := by
        rw [Real.rpow_add (by norm_num), mul_comm (s/(c+s)), mul_comm (c/(c+s)),
          Real.rpow_mul (by norm_num), Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) hsp,
          Real.rpow_logb (by norm_num) (by norm_num) hrk]

end

/-- **S+.** If the character table is a finite sum of matrices `M g`, then for `s, c > 0`
with `c² + s² = 1`, `N^{(1+s)/(c+s)} ≤ ∑ |supp M g|^{s/(c+s)} (rank M g)^{c/(c+s)}`. -/
theorem splus {G : Type} [AddCommGroup G] [Fintype G] {F : Type} [Field F] (h : Admissible G F)
    {ι : Type*} (t : Finset ι) (M : ι → Matrix (Character G F) G F)
    (hsum : ∑ g ∈ t, M g = fourierMatrix G F) {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hu : c^2 + s^2 = 1) :
    (Fintype.card G : ℝ) ^ ((1+s)/(c+s)) ≤
      ∑ g ∈ t, (supp (M g) : ℝ) ^ (s/(c+s)) * ((M g).rank : ℝ) ^ (c/(c+s)) := by
  obtain ⟨P, hP⟩ := exists_plane F
  have hval := fourier_rectangleValue P hP h hs.le hu
  have hN : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hcs : 0 < c + s := by linarith
  have hleft : rectangleValue (fourierPhasePrice P) (fourierMatrix G F) s c =
      (Fintype.card G : ℝ) ^ ((1+s)/(c+s)) := by
    rw [hval, show (2+2*s) * Real.logb 2 (Fintype.card G) / (2*(c+s)) =
        Real.logb 2 (Fintype.card G) * ((1+s)/(c+s)) by field_simp,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hN]
  rw [← hleft, ← hsum]
  exact (value_sum_le P hP hs hc t M).trans
    (Finset.sum_le_sum fun g _ ↦ value_le_supp_rank P hP hs hc (M g))

end
end DLin
