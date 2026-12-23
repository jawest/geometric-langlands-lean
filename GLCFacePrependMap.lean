import GLCFacePrepend

/-! Prepending zero on the full standard simplex and its simplicial
identities. This follows the same construction as Mathlib's
AlgebraicTopology/ExtraDegeneracy.lean, Apache 2.0. -/
open CategoryTheory
namespace GLCFacePrependMap
open GLCFacePrepend
set_option autoImplicit false
set_option warningAsError true

theorem prepend_monotone {n m : ℕ} {f : Fin (n+1) → Fin (m+1)}
    (h : Monotone f) : Monotone (prepend f) := by
  intro a b le
  cases a using Fin.cases with
  | zero => rw [prepend_zero]; exact Fin.zero_le _
  | succ a =>
    cases b using Fin.cases with
    | zero => exact False.elim (Fin.succ_ne_zero _ (le_antisymm le (Fin.zero_le _)))
    | succ b => exact h (Fin.succ_le_succ_iff.mp le)

def shift {n : ℕ} {i : SimplexCategory} (f : SimplexCategory.mk n ⟶ i) :
    SimplexCategory.mk (n+1) ⟶ i :=
  SimplexCategory.Hom.mk ⟨prepend f.toOrderHom, prepend_monotone f.toOrderHom.monotone⟩

@[simp] theorem shift_zero {n : ℕ} {i : SimplexCategory} (f : SimplexCategory.mk n ⟶ i) :
    (shift f).toOrderHom 0 = 0 := rfl

@[simp] theorem shift_succ {n : ℕ} {i : SimplexCategory} (f : SimplexCategory.mk n ⟶ i)
    (j : Fin (n+1)) : (shift f).toOrderHom j.succ = f.toOrderHom j := rfl

theorem shift_nondegenerate_iff {n : ℕ} {i : SimplexCategory} (f : SimplexCategory.mk n ⟶ i) :
    Mono (shift f) ↔ Mono f ∧ f.toOrderHom 0 ≠ 0 := by
  rw [SimplexCategory.mono_iff_injective, SimplexCategory.mono_iff_injective]
  exact prepend_injective_iff f.toOrderHom.monotone

theorem shift_face_zero {n : ℕ} {i : SimplexCategory} (f : SimplexCategory.mk n ⟶ i) :
    SimplexCategory.δ (0 : Fin (n+2)) ≫ shift f = f := by
  apply SimplexCategory.Hom.ext
  ext j : 2
  change (shift f).toOrderHom ((0 : Fin (n+2)).succAbove j) = f.toOrderHom j
  rw [Fin.zero_succAbove, shift_succ]

theorem shift_face_succ {n : ℕ} {i : SimplexCategory} (f : SimplexCategory.mk (n+1) ⟶ i)
    (j : Fin (n+2)) :
    SimplexCategory.δ j.succ ≫ shift f = shift (SimplexCategory.δ j ≫ f) := by
  apply SimplexCategory.Hom.ext
  ext x : 2
  change (shift f).toOrderHom (j.succ.succAbove x) =
    (shift (SimplexCategory.δ j ≫ f)).toOrderHom x
  cases x using Fin.cases with
  | zero => rw [Fin.succ_succAbove_zero, shift_zero, shift_zero]
  | succ x =>
    rw [Fin.succ_succAbove_succ, shift_succ, shift_succ]
    rfl

end GLCFacePrependMap
