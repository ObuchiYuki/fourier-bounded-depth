import DLin.Spectral
import DLin.Paths

/-!
# Proposition D: layered depth-`d` linear circuits for the character table

For a finite abelian group `G` of order `N` and a field `F` in which `G` is admissible, every
layered linear circuit with `d = k + 2` layers of wires computing the character table satisfies

  `N^{(1 + √(1 + (d-1)²))/d} ≤ 2 · B^{2(d-1)} · (∏ wires per layer)^{1/d}`,

where `B = ⌊log₂ S⌋ + 1` and `S` is the total number of wires; hence also
`N^{e(1/d)} ≤ (2/d) · B^{2(d-1)} · S` and `B ≤ 1 + log₂ S`.
-/

namespace DLin

set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open OAI.LinearAlgebra.FiniteFourier

namespace LCirc

variable {K : Type} [Field K] {I O : Type} [Fintype I] [Fintype O] {k m : ℕ}
variable (C : LCirc K I O k m)

lemma card_live_le :
    ((Finset.univ.filter fun g : Fin (k+1) → C.Cls ↦ ∀ i, (g i).isSome).card : ℝ) ≤
      (C.B : ℝ) ^ (2 * (k+1)) := by
  rw [← Fintype.card_subtype]
  have hinj : Function.Injective
      (fun g : {g : Fin (k+1) → C.Cls // ∀ i, (g i).isSome} ↦ fun i ↦ (g.1 i).get (g.2 i)) := by
    intro g g' h
    apply Subtype.ext; funext i
    have := congrFun h i
    simp only at this
    exact Option.get_inj.mp this
  have := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
  calc ((Fintype.card {g : Fin (k+1) → C.Cls // ∀ i, (g i).isSome} : ℕ) : ℝ)
      ≤ ((C.B * C.B) ^ (k+1) : ℕ) := by exact_mod_cast this
    _ = (C.B : ℝ) ^ (2 * (k+1)) := by push_cast; rw [pow_mul, sq]

end LCirc

/-- **Proposition D** (product form). -/
theorem depthD_lower {G : Type} [AddCommGroup G] [Fintype G] {F : Type} [Field F]
    (h : Admissible G F) {k m : ℕ} (C : LCirc F G (Character G F) k m)
    (hC : C.matrix = fourierMatrix G F) :
    (Fintype.card G : ℝ) ^ ((1 + Real.sqrt (1 + ((k:ℝ)+1)^2)) / ((k:ℝ)+2)) ≤
      2 * (C.B : ℝ) ^ (2 * (k+1)) * (C.suppProd : ℝ) ^ (1 / ((k:ℝ)+2)) := by
  set r := Real.sqrt (1 + ((k:ℝ)+1)^2) with hr
  have hr2 : r ^ 2 = 1 + ((k:ℝ)+1)^2 := Real.sq_sqrt (by positivity)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  set s : ℝ := 1 / r
  set c : ℝ := ((k:ℝ)+1) / r
  have hs : 0 < s := by positivity
  have hc : 0 < c := by positivity
  have hu : c^2 + s^2 = 1 := by
    simp only [c, s, div_pow, hr2]; field_simp; ring
  have hcs : c + s = ((k:ℝ)+2) / r := by simp only [c, s]; field_simp; ring
  have hθ1 : s / (c+s) = 1 / ((k:ℝ)+2) := by rw [hcs]; simp only [s]; field_simp
  have hθ2 : c / (c+s) = ((k:ℝ)+1) * (1 / ((k:ℝ)+2)) := by
    rw [hcs]; simp only [c]; field_simp
  have hexp : (1+s)/(c+s) = (1 + r) / ((k:ℝ)+2) := by
    rw [hcs]; simp only [s]; field_simp; ring
  have hsum : ∑ g ∈ Finset.univ, C.last * C.lowG k g = fourierMatrix G F :=
    C.matrix_eq_sum.symm.trans hC
  have hS := splus h Finset.univ _ hsum hs hc hu
  rw [hexp, hθ1, hθ2] at hS
  set a : ℝ := 1 / ((k:ℝ)+2)
  have ha : 0 < a := by positivity
  set P : ℝ := (C.suppProd : ℝ)
  -- each term is at most `2 P^a` on live groups and `0` on dead groups
  have hterm : ∀ g : Fin (k+1) → C.Cls,
      (supp (C.last * C.lowG k g) : ℝ) ^ a * ((C.last * C.lowG k g).rank : ℝ) ^ (((k:ℝ)+1) * a) ≤
        if ∀ i, (g i).isSome then 2 * P ^ a else 0 := by
    intro g
    split_ifs with hg
    · set x : ℝ := (supp (C.last * C.lowG k g) : ℝ)
      set y : ℝ := ((C.last * C.lowG k g).rank : ℝ)
      have hx : 0 ≤ x := by positivity
      have hy : 0 ≤ y := by positivity
      have hG : x * y ^ (k+1) ≤ 2 ^ (k+2) * P := by
        have := C.lemmaG g hg
        simp only [x, y, P]; exact_mod_cast this
      calc x ^ a * y ^ (((k:ℝ)+1) * a) = (x * y ^ (k+1)) ^ a := by
            rw [Real.rpow_mul hy, Real.mul_rpow hx (by positivity)]
            norm_cast
        _ ≤ (2 ^ (k+2) * P) ^ a := Real.rpow_le_rpow (by positivity) hG ha.le
        _ = 2 * P ^ a := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            simp only [a]; push_cast
            rw [mul_one_div_cancel (by positivity), Real.rpow_one]
    · rw [C.dead_matrix g hg]
      simp [supp, Real.zero_rpow ha.ne']
  calc (Fintype.card G : ℝ) ^ ((1 + r) / ((k:ℝ)+2))
      ≤ ∑ g, (if ∀ i, (g i).isSome then 2 * P ^ a else 0) :=
        hS.trans (Finset.sum_le_sum fun g _ ↦ hterm g)
    _ = ((Finset.univ.filter fun g : Fin (k+1) → C.Cls ↦ ∀ i, (g i).isSome).card : ℝ) *
          (2 * P ^ a) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C.B : ℝ) ^ (2 * (k+1)) * (2 * P ^ a) :=
        mul_le_mul_of_nonneg_right C.card_live_le (by positivity)
    _ = 2 * (C.B : ℝ) ^ (2 * (k+1)) * P ^ a := by ring

namespace LCirc

variable {K : Type} [Field K] {I O : Type} [Fintype I] [Fintype O] {k m : ℕ}
variable (C : LCirc K I O k m)

/-- Layer sizes, indexed `0, …, k+1`. -/
def layerSupp (i : ℕ) : ℝ :=
  if i = 0 then supp C.first else if i ≤ k then supp (C.mid (i-1)) else supp C.last

lemma prod_layerSupp : ∏ i ∈ Finset.range (k+2), C.layerSupp i = (C.suppProd : ℝ) := by
  rw [Finset.prod_range_succ, Finset.prod_range_succ']
  have hmid : ∏ i ∈ Finset.range k, C.layerSupp (i+1) = ∏ i ∈ Finset.range k, (supp (C.mid i) : ℝ) :=
    Finset.prod_congr rfl fun i hi ↦ by
      have := Finset.mem_range.mp hi
      simp [layerSupp, show i + 1 ≤ k by omega]
  have h0 : C.layerSupp 0 = supp C.first := by simp [layerSupp]
  have hl : C.layerSupp (k+1) = supp C.last := by simp [layerSupp]
  rw [hmid, h0, hl, suppProd]; push_cast; ring

lemma sum_layerSupp : ∑ i ∈ Finset.range (k+2), C.layerSupp i = (C.wires : ℝ) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∑ i ∈ Finset.range k, C.layerSupp (i+1) = ∑ i ∈ Finset.range k, (supp (C.mid i) : ℝ) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have := Finset.mem_range.mp hi
      simp [layerSupp, show i + 1 ≤ k by omega]
  have h0 : C.layerSupp 0 = supp C.first := by simp [layerSupp]
  have hl : C.layerSupp (k+1) = supp C.last := by simp [layerSupp]
  rw [hmid, h0, hl, wires]; push_cast; ring

/-- AM–GM: `(∏ layer sizes)^{1/d} ≤ S/d`. -/
lemma suppProd_rpow_le : (C.suppProd : ℝ) ^ (1 / ((k:ℝ)+2)) ≤ (C.wires : ℝ) / ((k:ℝ)+2) := by
  have hz : ∀ i ∈ Finset.range (k+2), 0 ≤ C.layerSupp i := by
    intro i _; unfold layerSupp; split_ifs <;> positivity
  have h := Real.geom_mean_le_arith_mean_weighted (Finset.range (k+2))
    (fun _ ↦ 1 / ((k:ℝ)+2)) C.layerSupp (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp) hz
  rw [Real.finsetProd_rpow _ _ hz, prod_layerSupp, ← Finset.mul_sum, sum_layerSupp] at h
  simpa [one_div, div_eq_inv_mul] using h

lemma B_le_log : (C.B : ℝ) ≤ 1 + Real.logb 2 C.wires := by
  have := Real.natLog_le_logb C.wires 2
  simp only [Nat.cast_ofNat] at this
  simp only [B]; push_cast; linarith

end LCirc

/-- **Proposition D** (in terms of the total number of wires `S` and the depth `d = k + 2`):
`N^{(1 + √(1 + (d-1)²))/d} ≤ (2/d) · (1 + log₂ S)^{2(d-1)} · S`. -/
theorem depthD_lower_wires {G : Type} [AddCommGroup G] [Fintype G] {F : Type} [Field F]
    (h : Admissible G F) {k m : ℕ} (C : LCirc F G (Character G F) k m)
    (hC : C.matrix = fourierMatrix G F) :
    (Fintype.card G : ℝ) ^ ((1 + Real.sqrt (1 + ((k:ℝ)+1)^2)) / ((k:ℝ)+2)) ≤
      2 / ((k:ℝ)+2) * (1 + Real.logb 2 C.wires) ^ (2 * (k+1)) * C.wires := by
  refine (depthD_lower h C hC).trans ?_
  have hB : (C.B : ℝ) ^ (2 * (k+1)) ≤ (1 + Real.logb 2 C.wires) ^ (2 * (k+1)) :=
    pow_le_pow_left₀ (by positivity) C.B_le_log _
  have hA := C.suppProd_rpow_le
  calc 2 * (C.B : ℝ) ^ (2 * (k+1)) * (C.suppProd : ℝ) ^ (1 / ((k:ℝ)+2))
      ≤ 2 * (1 + Real.logb 2 C.wires) ^ (2 * (k+1)) * ((C.wires : ℝ) / ((k:ℝ)+2)) := by
        have hL : (0:ℝ) ≤ 1 + Real.logb 2 C.wires :=
          le_trans (by positivity : (0:ℝ) ≤ C.B) C.B_le_log
        gcongr
    _ = _ := by ring

end
end DLin
