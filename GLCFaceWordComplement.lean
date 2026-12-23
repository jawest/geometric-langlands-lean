import GLCFaceWordNormal
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-! The chronological increasing word is read from the complement of
the resulting actual order embedding. -/
open CategoryTheory
namespace GLCFaceWordComplement
open GLCFaceWordNormal
set_option autoImplicit false
set_option warningAsError true

def simplex : System SimplexCategory where
  obj := SimplexCategory.mk
  face _ i := SimplexCategory.δ i
  comm _ _ _ h := SimplexCategory.δ_comp_δ h

abbrev injection {n m : ℕ} (w : Word n m) : Fin (n+1) → Fin (m+1) :=
  (eval simplex w).toOrderHom

theorem injection_cons {n m : ℕ} (a : Fin (n+2)) (w : Word (n+1) m) (v : Fin (n+1)) :
    injection (.cons a w) v = injection w (a.succAbove v) := rfl

theorem injection_injective {n m : ℕ} (w : Word n m) :
    Function.Injective (injection w) := by
  induction w with
  | nil n => exact fun _ _ h => h
  | cons a w ih =>
    change Function.Injective (injection w ∘ a.succAbove)
    exact ih.comp Fin.succAbove_right_injective

theorem fixes_below {n m : ℕ} (w : Word n m) (x : Fin (n+1))
    (h : ∀ k ∈ slots w, x.val < k) :
    (injection w x).val = x.val := by
  induction w with
  | nil n => rfl
  | cons a w ih =>
    have ha : x.castSucc < a := h a.val (by simp [slots])
    rw [injection_cons, Fin.succAbove_of_castSucc_lt _ _ ha]
    exact ih x.castSucc (fun k hk => h k (by simp [slots, hk]))

theorem missing_iff {n m : ℕ} (w : Word n m) (hs : List.Sorted (· < ·) (slots w))
    (y : Fin (m+1)) :
    y ∉ Set.range (injection w) ↔ y.val ∈ slots w := by
  induction w with
  | nil n =>
    simp only [slots, List.not_mem_nil, iff_false, not_not]
    exact ⟨y, rfl⟩
  | cons a w ih =>
    have hw := List.sorted_cons.mp (show List.Sorted (· < ·) (a.val :: slots w) from hs)
    have ha : (injection w a).val = a.val := fixes_below w a hw.1
    have hs' := ih hw.2 y
    constructor
    · intro h
      by_cases h' : y ∈ Set.range (injection w)
      · obtain ⟨x, hx⟩ := h'
        have hxa : x = a := by
          by_contra hne
          obtain ⟨z,hz⟩ := Fin.exists_succAbove_eq hne
          exact h ⟨z, (injection_cons a w z).trans (by rw [hz,hx])⟩
        simp only [slots, List.mem_cons]
        left
        rw [← hx, hxa, ha]
      · exact List.mem_cons_of_mem _ (hs'.mp h')
    · intro h hy
      obtain ⟨z,hz⟩ := hy
      rw [injection_cons] at hz
      change y.val ∈ a.val :: slots w at h
      rcases List.mem_cons.mp h with he | he
      · have hya : y = injection w a := Fin.ext (he.trans ha.symm)
        have : a.succAbove z = a := injection_injective w (hz.trans hya)
        exact Fin.succAbove_ne a z this
      · exact (hs'.mpr he) ⟨a.succAbove z,hz⟩

theorem slot_bound {n m : ℕ} (w : Word n m) : ∀ k ∈ slots w, k ≤ m := by
  have between {n m : ℕ} (w : Word n m) : n ≤ m := by
    induction w with
    | nil => exact le_rfl
    | cons a w ih => exact Nat.le_trans (Nat.le_succ _) ih
  induction w with
  | nil => simp [slots]
  | cons a w ih =>
    intro k hk
    change k ∈ a.val :: slots w at hk
    rcases List.mem_cons.mp hk with h | h
    · subst k
      exact (Nat.le_of_lt_succ a.isLt).trans (between w)
    · exact ih k h

theorem sorted_unique {n m : ℕ} (v w : Word n m)
    (hv : List.Sorted (· < ·) (slots v)) (hw : List.Sorted (· < ·) (slots w))
    (he : eval simplex v = eval simplex w) : v = w := by
  apply slots_injective
  apply hv.eq_of_mem_iff hw
  intro k
  constructor
  · intro hk
    let y : Fin (m+1) := ⟨k, Nat.lt_of_le_of_lt (slot_bound v k hk) (Nat.lt_succ_self m)⟩
    have h := (missing_iff v hv y).mpr hk
    change y ∉ Set.range ((eval simplex v).toOrderHom) at h
    rw [he] at h
    exact (missing_iff w hw y).mp h
  · intro hk
    let y : Fin (m+1) := ⟨k, Nat.lt_of_le_of_lt (slot_bound w k hk) (Nat.lt_succ_self m)⟩
    have h := (missing_iff w hw y).mpr hk
    change y ∉ Set.range ((eval simplex w).toOrderHom) at h
    rw [← he] at h
    exact (missing_iff v hv y).mp h

universe u v
theorem eval_wellDefined {C : Type u} [Category.{v} C] (X : System C) {n m : ℕ}
    (v w : Word n m) (h : eval simplex v = eval simplex w) : eval X v = eval X w := by
  have hnorm : normalize v = normalize w :=
    sorted_unique _ _ (admissible_normalize v).sorted (admissible_normalize w).sorted
      (by simpa only [eval_normalize] using h)
  rw [← eval_normalize X v, ← eval_normalize X w, hnorm]

example : injection testWord 0 = (2 : Fin 4) := by
  decide

end GLCFaceWordComplement
