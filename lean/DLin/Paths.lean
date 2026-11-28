import DLin.Bounds

/-! # Path counting, pairing with the wires, and dead groups -/

namespace DLin

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical
open Matrix

lemma not_of_card_filter_eq_zero {α : Type*} [Fintype α] {p : α → Prop} [DecidablePred p]
    (h : (Finset.univ.filter p).card = 0) (x : α) : ¬ p x := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  exact h (Finset.mem_univ x)

lemma rowSum_diag_mul {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R]
    (d : R → ℕ) (X : Matrix R C ℕ) (j : R) :
    ∑ y, (diagonal d * X) j y = d j * ∑ y, X j y := by
  simp [Matrix.diagonal_mul, Finset.mul_sum]

lemma rowSum_mul {R Z C : Type*} [Fintype Z] [Fintype C] (A : Matrix R Z ℕ) (X : Matrix Z C ℕ)
    (j : R) : ∑ y, (A * X) j y = ∑ j', A j j' * ∑ y, X j' y := by
  simp only [Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_comm

namespace LCirc

variable {K : Type} [Field K] {I O : Type} [Fintype I] [Fintype O] {k m : ℕ}
variable (C : LCirc K I O k m)

/-- Pattern version of `lowG` over `ℕ`: counts the paths. -/
def plowG : (t : ℕ) → (Fin (t+1) → C.Cls) → Matrix (Fin m) I ℕ
  | 0, g => C.sel ℕ 0 (g 0) * pat C.first
  | t + 1, g => C.sel ℕ (t+1) (g (Fin.last _)) * (pat (C.mid t) * plowG t (Fin.init g))

lemma dom_sel (t : ℕ) (a : C.Cls) : Dom (C.sel K t a) (C.sel ℕ t a) := by
  intro x y h
  unfold sel at h ⊢
  by_cases hxy : x = y
  · subst hxy
    rw [diagonal_apply_eq] at h ⊢
    split_ifs at h ⊢ with hc
    · exact le_rfl
    · exact absurd rfl h
  · rw [diagonal_apply_ne _ hxy] at h; exact absurd rfl h

lemma dom_lowG : ∀ (t : ℕ) (g : Fin (t+1) → C.Cls), Dom (C.lowG t g) (C.plowG t g)
  | 0, g => (C.dom_sel 0 _).mul (dom_pat _)
  | t + 1, g => (C.dom_sel _ _).mul ((dom_pat _).mul (dom_lowG t _))

/-- First coordinate of a class. -/
def aOf : C.Cls → ℕ
  | some p => p.1.val
  | none => 0

/-- Second coordinate of a class. -/
def bOf : C.Cls → ℕ
  | some p => p.2.val
  | none => 0

/-- `∏_{s ≤ t} 2^{a_s + 1}`. -/
def Rb : (t : ℕ) → (Fin (t+1) → C.Cls) → ℕ
  | 0, g => 2 ^ (C.aOf (g 0) + 1)
  | t + 1, g => 2 ^ (C.aOf (g (Fin.last _)) + 1) * Rb t (Fin.init g)

lemma indeg_lt {t : ℕ} (ht : t ≤ k) {j : Fin m} {x : C.Cls} (hx : x.isSome)
    (hj : C.cls t j = x) : C.indeg t j < 2 ^ (C.aOf x + 1) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := Option.isSome_iff_exists.mp hx
  exact (C.cls_some ht hj).2.1

lemma outdeg_lt {t : ℕ} (ht : t ≤ k) {j : Fin m} {x : C.Cls} (hx : x.isSome)
    (hj : C.cls t j = x) : C.outdeg t j < 2 ^ (C.bOf x + 1) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := Option.isSome_iff_exists.mp hx
  exact (C.cls_some ht hj).2.2.2

lemma sel_apply_mul_rowSum (t : ℕ) (a : C.Cls) (X : Matrix (Fin m) I ℕ) (j : Fin m) :
    ∑ y, (C.sel ℕ t a * X) j y = (if C.cls t j = a then 1 else 0) * ∑ y, X j y := by
  unfold sel; exact rowSum_diag_mul _ _ _

/-- Row sums of the path-count matrix. -/
theorem rowSum_le : ∀ (t : ℕ), t ≤ k → ∀ (g : Fin (t+1) → C.Cls), (∀ i, (g i).isSome) →
    ∀ j, ∑ y, C.plowG t g j y ≤ if C.cls t j = g (Fin.last t) then C.Rb t g else 0
  | 0, ht, g, hg, j => by
    have hl : g (Fin.last 0) = g 0 := rfl
    simp only [plowG, hl]
    rw [sel_apply_mul_rowSum, pat_row_sum]
    split_ifs with hc
    · rw [one_mul]
      exact (C.indeg_lt ht (hg 0) hc).le
    · simp
  | t + 1, ht, g, hg, j => by
    simp only [plowG]
    rw [sel_apply_mul_rowSum, rowSum_mul]
    split_ifs with hc
    · rw [one_mul]
      have hrs : ∀ j', ∑ y, C.plowG t (Fin.init g) j' y ≤ C.Rb t (Fin.init g) := by
        intro j'
        refine (rowSum_le t (by omega) (Fin.init g) (fun i ↦ hg _) j').trans ?_
        split_ifs <;> simp
      calc ∑ j', pat (C.mid t) j j' * ∑ y, C.plowG t (Fin.init g) j' y
          ≤ ∑ j', pat (C.mid t) j j' * C.Rb t (Fin.init g) :=
            Finset.sum_le_sum fun j' _ ↦ Nat.mul_le_mul_left _ (hrs j')
        _ = C.indeg (t+1) j * C.Rb t (Fin.init g) := by
            rw [← Finset.sum_mul, pat_row_sum]; rfl
        _ ≤ 2 ^ (C.aOf (g (Fin.last _)) + 1) * C.Rb t (Fin.init g) :=
            Nat.mul_le_mul_right _ (C.indeg_lt ht (hg _) hc).le
        _ = C.Rb (t+1) g := rfl
    · simp

/-- Total number of paths of a live group. -/
theorem total_le (g : Fin (k+1) → C.Cls) (hg : ∀ i, (g i).isSome) :
    ∑ x, ∑ y, (pat C.last * C.plowG k g) x y ≤
      C.cnt k (g (Fin.last k)) * 2 ^ (C.bOf (g (Fin.last k)) + 1) * C.Rb k g := by
  have hsum : ∑ x, ∑ y, (pat C.last * C.plowG k g) x y =
      ∑ j, (∑ x, pat C.last x j) * ∑ y, C.plowG k g j y := by
    rw [Finset.sum_congr rfl fun x _ ↦ rowSum_mul _ _ x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hsum]
  have hout : ∀ j, ∑ x, pat C.last x j = C.outdeg k j := by
    intro j; rw [pat_col_sum]; simp [outdeg]
  calc ∑ j, (∑ x, pat C.last x j) * ∑ y, C.plowG k g j y
      ≤ ∑ j, (if C.cls k j = g (Fin.last k) then
          2 ^ (C.bOf (g (Fin.last k)) + 1) * C.Rb k g else 0) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [hout]
        have h1 := C.rowSum_le k le_rfl g hg j
        split_ifs at h1 ⊢ with hc
        · exact Nat.mul_le_mul (C.outdeg_lt le_rfl (hg _) hc).le h1
        · simp at h1; simp [h1]
    _ = C.cnt k (g (Fin.last k)) * 2 ^ (C.bOf (g (Fin.last k)) + 1) * C.Rb k g := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_assoc]; rfl

/-! ## Pairing the class sizes with the wires -/

lemma cnt_mul_le_Sin {t : ℕ} (ht : t ≤ k) {x : C.Cls} (hx : x.isSome) :
    C.cnt t x * 2 ^ (C.aOf x) ≤ C.Sin t := by
  obtain ⟨⟨a, b⟩, rfl⟩ := Option.isSome_iff_exists.mp hx
  rw [← C.sum_indeg, cnt, ← smul_eq_mul, ← Finset.sum_const]
  calc ∑ _j ∈ Finset.univ.filter (fun j ↦ C.cls t j = some (a, b)), 2 ^ C.aOf (some (a, b))
      ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ C.cls t j = some (a, b)), C.indeg t j :=
        Finset.sum_le_sum fun j hj ↦ (C.cls_some ht (Finset.mem_filter.mp hj).2).1
    _ ≤ ∑ j, C.indeg t j := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

lemma cnt_mul_le_Sout {t : ℕ} (ht : t ≤ k) {x : C.Cls} (hx : x.isSome) :
    C.cnt t x * 2 ^ (C.bOf x) ≤ C.Sout t := by
  obtain ⟨⟨a, b⟩, rfl⟩ := Option.isSome_iff_exists.mp hx
  rw [← C.sum_outdeg, cnt, ← smul_eq_mul, ← Finset.sum_const]
  calc ∑ _j ∈ Finset.univ.filter (fun j ↦ C.cls t j = some (a, b)), 2 ^ C.bOf (some (a, b))
      ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ C.cls t j = some (a, b)), C.outdeg t j :=
        Finset.sum_le_sum fun j hj ↦ (C.cls_some ht (Finset.mem_filter.mp hj).2).2.2.1
    _ ≤ ∑ j, C.outdeg t j := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- `∏_{s ≤ t} Sin s`. -/
def prodSin : ℕ → ℕ
  | 0 => C.Sin 0
  | t + 1 => C.Sin (t+1) * prodSin t

lemma prodSin_eq : ∀ t, C.prodSin t = supp C.first * ∏ i ∈ Finset.range t, supp (C.mid i)
  | 0 => by simp [prodSin, Sin]
  | t + 1 => by rw [prodSin, prodSin_eq t, Finset.prod_range_succ]; simp only [Sin]; ring

theorem Rb_mul_prodC : ∀ (t : ℕ), t ≤ k → ∀ (g : Fin (t+1) → C.Cls), (∀ i, (g i).isSome) →
    C.Rb t g * C.prodC t g ≤ 2 ^ (t+1) * C.prodSin t
  | 0, ht, g, hg => by
    have := C.cnt_mul_le_Sin ht (hg 0)
    simp only [Rb, prodC, prodSin, pow_succ]
    nlinarith
  | t + 1, ht, g, hg => by
    have h1 := C.cnt_mul_le_Sin ht (hg (Fin.last _))
    have h2 := Rb_mul_prodC t (by omega) (Fin.init g) (fun i ↦ hg _)
    simp only [Rb, prodC, prodSin]
    calc 2 ^ (C.aOf (g (Fin.last (t+1))) + 1) * C.Rb t (Fin.init g) *
          (C.cnt (t+1) (g (Fin.last (t+1))) * C.prodC t (Fin.init g))
        = 2 * (C.cnt (t+1) (g (Fin.last (t+1))) * 2 ^ (C.aOf (g (Fin.last (t+1))))) *
            (C.Rb t (Fin.init g) * C.prodC t (Fin.init g)) := by ring
      _ ≤ 2 * C.Sin (t+1) * (2 ^ (t+1) * C.prodSin t) := by gcongr
      _ = 2 ^ (t + 1 + 1) * (C.Sin (t+1) * C.prodSin t) := by ring

/-- **Lemma G** for a live group. -/
theorem lemmaG (g : Fin (k+1) → C.Cls) (hg : ∀ i, (g i).isSome) :
    supp (C.last * C.lowG k g) * (C.last * C.lowG k g).rank ^ (k+1) ≤ 2 ^ (k+2) * C.suppProd := by
  have hs := (supp_le_of_dom ((dom_pat C.last).mul (C.dom_lowG k g))).trans (C.total_le g hg)
  have hr : (C.last * C.lowG k g).rank ^ (k+1) ≤ C.prodC k g :=
    (Nat.pow_le_pow_left (Matrix.rank_mul_le_right _ _) _).trans (C.rank_pow_le k g)
  have hq := C.Rb_mul_prodC k le_rfl g hg
  have ho := C.cnt_mul_le_Sout le_rfl (hg (Fin.last k))
  have hSout : C.Sout k = supp C.last := by simp [Sout]
  have hprod : C.suppProd = C.prodSin k * supp C.last := by rw [prodSin_eq]; rfl
  calc supp (C.last * C.lowG k g) * (C.last * C.lowG k g).rank ^ (k+1)
      ≤ (C.cnt k (g (Fin.last k)) * 2 ^ (C.bOf (g (Fin.last k)) + 1) * C.Rb k g) * C.prodC k g :=
        Nat.mul_le_mul hs hr
    _ = 2 * (C.cnt k (g (Fin.last k)) * 2 ^ (C.bOf (g (Fin.last k)))) *
          (C.Rb k g * C.prodC k g) := by ring
    _ ≤ 2 * C.Sout k * (2 ^ (k+1) * C.prodSin k) := by gcongr
    _ = 2 ^ (k+2) * C.suppProd := by rw [hSout, hprod]; ring

/-! ## Dead groups -/

lemma kill {Z W : Type*} (t : ℕ) (X : Matrix Z (Fin m) K) (Y : Matrix (Fin m) W K)
    (hX : ∀ j, C.outdeg t j = 0 → ∀ z, X z j = 0)
    (hY : ∀ j, C.indeg t j = 0 → ∀ w, Y j w = 0) : X * (C.sel K t none * Y) = 0 := by
  ext z w
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  unfold sel
  rw [Matrix.diagonal_mul]
  by_cases hc : C.cls t j = none
  · rcases C.cls_none hc with h | h
    · simp [hY j h w]
    · simp [hX j h z]
  · simp [hc]

theorem dead : ∀ (t : ℕ), t ≤ k → ∀ (g : Fin (t+1) → C.Cls), (∃ i, g i = none) →
    ∀ {Z : Type} (X : Matrix Z (Fin m) K), (∀ j, C.outdeg t j = 0 → ∀ z, X z j = 0) →
      X * C.lowG t g = 0
  | 0, ht, g, ⟨i, hi⟩, Z, X, hX => by
    have : g 0 = none := by rw [Subsingleton.elim (0 : Fin 1) i]; exact hi
    simp only [lowG, this]
    refine C.kill 0 X _ hX fun j hj y ↦ ?_
    simp only [indeg] at hj
    simpa using not_of_card_filter_eq_zero hj y
  | t + 1, ht, g, ⟨i, hi⟩, Z, X, hX => by
    by_cases hl : g (Fin.last _) = none
    · simp only [lowG, hl]
      refine C.kill (t+1) X _ hX fun j hj w ↦ ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      simp only [indeg] at hj
      have := not_of_card_filter_eq_zero hj j'
      simp only [ne_eq, not_not] at this
      simp [this]
    · have hi' : ∃ i', Fin.init g i' = none := by
        refine Fin.lastCases (motive := fun i ↦ g i = none → ∃ i', Fin.init g i' = none)
          (fun h ↦ absurd h hl) (fun i' h ↦ ⟨i', h⟩) i hi
      have hz : C.mid t * C.lowG t (Fin.init g) = 0 := by
        refine dead t (by omega) (Fin.init g) hi' (C.mid t) fun j hj z ↦ ?_
        have hne : t ≠ k := by omega
        simp only [outdeg, hne, ite_false] at hj
        simpa using not_of_card_filter_eq_zero hj z
      simp only [lowG, hz, Matrix.mul_zero]

theorem dead_matrix (g : Fin (k+1) → C.Cls) (hg : ¬ ∀ i, (g i).isSome) :
    C.last * C.lowG k g = 0 := by
  push Not at hg
  obtain ⟨i, hi⟩ := hg
  refine C.dead k le_rfl g ⟨i, by simpa using hi⟩ C.last fun j hj z ↦ ?_
  simp only [outdeg, ite_true] at hj
  simpa using not_of_card_filter_eq_zero hj z

end LCirc
end
end DLin
