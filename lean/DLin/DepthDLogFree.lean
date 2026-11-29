import DLin.DepthD
import DLin.Kronecker

/-! Tensor powers remove the polynomial-in-log overhead from Proposition D. -/

namespace DLin

noncomputable section
open scoped Classical Kronecker
open Filter OAI.LinearAlgebra.FiniteFourier

private def characterSquareEquiv (G F : Type) [AddCommGroup G] [Field F] :
    Character G F × Character G F ≃ Character (G × G) F :=
  let e : Character G F × Character G F ≃
      ((Multiplicative G × Multiplicative G) →* Fˣ) :=
    { toFun := fun χ ↦ χ.1.coprod χ.2
      invFun := fun χ ↦ (χ.comp (MonoidHom.inl _ _), χ.comp (MonoidHom.inr _ _))
      left_inv := fun _ ↦ Prod.ext (MonoidHom.coprod_comp_inl _ _)
        (MonoidHom.coprod_comp_inr _ _)
      right_inv := MonoidHom.coprod_unique }
  e.trans ((MulEquiv.prodMultiplicative (G := G) (H := G)).symm.monoidHomCongrLeftEquiv)

private lemma fourierMatrix_square (G F : Type) [AddCommGroup G] [Field F] :
    Matrix.reindex (characterSquareEquiv G F) (Equiv.refl _)
      (fourierMatrix G F ⊗ₖ fourierMatrix G F) = fourierMatrix (G × G) F := by
  ext χ g
  obtain ⟨ψ, rfl⟩ := (characterSquareEquiv G F).surjective χ
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rfl

private lemma admissible_square {G F : Type} [AddCommGroup G] [Fintype G] [Field F]
    (h : Admissible G F) : Admissible (G × G) F := by
  refine ⟨?_, ?_⟩
  · simpa only [Fintype.card_prod, Nat.cast_mul] using mul_ne_zero h.1 h.1
  · simpa only [AddMonoid.exponent_prod, lcm_eq_nat_lcm, Nat.lcm_self] using h.2

/-- Iterated Kronecker squares, with a common depth and exactly multiplicative support products. -/
private lemma exists_kronecker_power {G F : Type} [AddCommGroup G] [Fintype G] [Field F]
    (h : Admissible G F) {k m : ℕ} (C : LCirc F G (Character G F) k m)
    (hC : C.matrix = fourierMatrix G F) (n : ℕ) :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (m' : ℕ)
        (D : LCirc F H (Character H F) k m'),
      Admissible H F ∧ D.matrix = fourierMatrix H F ∧
        Fintype.card H = Fintype.card G ^ (2 ^ n) ∧
        D.suppProd = C.suppProd ^ (2 ^ n) ∧ D.wires ≤ C.wires ^ (2 ^ n) := by
  induction n with
  | zero =>
    exact ⟨G, ‹AddCommGroup G›, ‹Fintype G›, m, C, h, hC, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨H, hGroup, hFinite, m', D, hD, hDF, hcard, hprod, hwires⟩ := ih
    let _ := hGroup
    let _ := hFinite
    let e := characterSquareEquiv H F
    refine ⟨H × H, inferInstance, inferInstance, m' * m', D.kroneckerSquare e,
      admissible_square hD, ?_, ?_, ?_, ?_⟩
    · rw [D.matrix_kroneckerSquare, hDF, fourierMatrix_square]
    · rw [Fintype.card_prod, ← sq, hcard, ← pow_mul, pow_succ]
    · rw [D.suppProd_kroneckerSquare, hprod, ← pow_mul, pow_succ]
    · exact (D.wires_kroneckerSquare_le e).trans (by
        rw [pow_succ (2 : ℕ) n, pow_mul]
        exact Nat.pow_le_pow_left hwires _)

private lemma le_of_tensor_power_le {x y A : ℝ} (hy : 0 < y) (hA : 0 < A) (q : ℕ)
    (h : ∀ n : ℕ, x ^ (2 ^ n) ≤ 2 * (A * (2 ^ n : ℕ)) ^ q * y ^ (2 ^ n)) : x ≤ y := by
  by_contra! hxy
  have hr : 1 < x / y := (one_lt_div hy).2 hxy
  have hpos : 0 < 2 * A ^ q := by positivity
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt q hr).const_mul (2 * A ^ q)
  rw [mul_zero] at hlim
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds zero_lt_one))
  have hs := hn (2 ^ n) (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hlarge := (div_le_iff₀ (pow_pos hy (2 ^ n))).2 (h n)
  rw [← div_pow, mul_pow, ← mul_assoc] at hlarge
  have hsmall : (2 * A ^ q) * (↑(2 ^ n : ℕ) ^ q / (x / y) ^ (2 ^ n)) < 1 := hs
  rw [← mul_div_assoc, div_lt_iff₀ (pow_pos (zero_lt_one.trans hr) _), one_mul] at hsmall
  exact hsmall.not_ge hlarge

/-- Proposition D with no logarithmic factor, in terms of the product of layer supports. -/
theorem depthD_lower_log_free {G : Type} [AddCommGroup G] [Fintype G] {F : Type} [Field F]
    (h : Admissible G F) {k m : ℕ} (C : LCirc F G (Character G F) k m)
    (hC : C.matrix = fourierMatrix G F) :
    (Fintype.card G : ℝ) ^ ((1 + Real.sqrt (1 + ((k:ℝ)+1)^2)) / ((k:ℝ)+2)) ≤
      (C.suppProd : ℝ) ^ (1 / ((k:ℝ)+2)) := by
  let e : ℝ := (1 + Real.sqrt (1 + ((k:ℝ)+1)^2)) / ((k:ℝ)+2)
  let a : ℝ := 1 / ((k:ℝ)+2)
  have hBpos : (0 : ℝ) < C.B := by unfold LCirc.B; positivity
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hP : 0 < (C.suppProd : ℝ) ^ a := by
    have h0 := (Real.rpow_pos_of_pos hN e).trans_le (depthD_lower h C hC)
    exact pos_of_mul_pos_right h0 (by positivity)
  apply le_of_tensor_power_le hP hBpos (2 * (k+1))
  intro n
  let p : ℕ := 2 ^ n
  obtain ⟨H, hGroup, hFinite, m', D, hD, hDF, hcard, hprod, hwires⟩ :=
    exists_kronecker_power h C hC n
  let _ := hGroup
  let _ := hFinite
  have hpow : C.wires ^ p < 2 ^ (C.B * p) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by positivity)
  have hB : (D.B : ℝ) ≤ (C.B : ℝ) * p := by
    exact_mod_cast Nat.succ_le_of_lt
      (Nat.log_lt_of_lt_pow' (by unfold LCirc.B; positivity) (hwires.trans_lt hpow))
  have hbound := depthD_lower hD D hDF
  change (Fintype.card H : ℝ) ^ e ≤ 2 * (D.B : ℝ) ^ (2 * (k+1)) * (D.suppProd : ℝ) ^ a at hbound
  rw [hcard, hprod, Nat.cast_pow, Nat.cast_pow,
    ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast_mul (by positivity),
    mul_comm (_ : ℝ) e, mul_comm (_ : ℝ) a,
    Real.rpow_mul_natCast (by positivity), Real.rpow_mul_natCast (by positivity)] at hbound
  exact hbound.trans (by gcongr)

/-- A layered depth-`d` circuit for the character table needs at least `d * N ^ e(1/d)` wires. -/
theorem depthD_lower_wires_log_free {G : Type} [AddCommGroup G] [Fintype G] {F : Type} [Field F]
    (h : Admissible G F) {k m : ℕ} (C : LCirc F G (Character G F) k m)
    (hC : C.matrix = fourierMatrix G F) :
    ((k:ℝ)+2) * (Fintype.card G : ℝ) ^ ((1 + Real.sqrt (1 + ((k:ℝ)+1)^2)) / ((k:ℝ)+2)) ≤
      C.wires := by
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).1
    ((depthD_lower_log_free h C hC).trans C.suppProd_rpow_le)

/-- The exact logarithmic size–depth trade-off, with `d = k + 2`. -/
theorem depthD_log_tradeoff {G : Type} [AddCommGroup G] [Fintype G] {F : Type} [Field F]
    (h : Admissible G F) {k m : ℕ} (C : LCirc F G (Character G F) k m)
    (hC : C.matrix = fourierMatrix G F) :
    Real.log (Fintype.card G) ≤
      ((k:ℝ)+2) * ((k:ℝ)+1 + Real.sqrt (1 + ((k:ℝ)+1)^2)) *
        Real.log ((C.wires : ℝ) / (((k:ℝ)+2) * Fintype.card G)) := by
  let d : ℝ := (k:ℝ)+2
  let a : ℝ := (k:ℝ)+1
  let r := Real.sqrt (1 + a^2)
  let N : ℝ := Fintype.card G
  have hd : 0 < d := by positivity
  have ha : 0 < a := by positivity
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hsq : r^2 = 1 + a^2 := Real.sq_sqrt (by positivity)
  have hd_eq : d = a + 1 := by dsimp [d, a]; ring
  have hN : 0 < N := by
    change (0 : ℝ) < Fintype.card G
    exact_mod_cast Fintype.card_pos
  have hbound : d * N ^ ((1+r)/d) ≤ C.wires := depthD_lower_wires_log_free h C hC
  have hpos : 0 < N ^ ((1+r)/d) := Real.rpow_pos_of_pos hN _
  have hS := (mul_pos hd hpos).trans_le hbound
  have hδ : (1+r)/d - 1 = 1 / (d * (a+r)) := by
    field_simp
    rw [hd_eq]
    nlinarith only [hsq]
  have hlog := Real.log_le_log (mul_pos hd hpos) hbound
  rw [Real.log_mul hd.ne' hpos.ne', Real.log_rpow hN] at hlog
  have hratio : Real.log N / (d * (a+r)) ≤ Real.log ((C.wires : ℝ) / (d*N)) := by
    rw [← one_div_mul_eq_div, ← hδ, Real.log_div hS.ne' (mul_pos hd hN).ne',
      Real.log_mul hd.ne' hN.ne']
    linarith
  exact (div_le_iff₀ (by positivity)).1 hratio |>.trans_eq (mul_comm _ _)

end
end DLin
