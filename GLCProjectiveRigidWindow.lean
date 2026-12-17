import GLCProjectiveAugmentWindow
import Mathlib.Algebra.Homology.Homotopy

/-! Bundle a contraction of three consecutive terms as a homotopy equivalence of ℤ-indexed cochain complexes. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Rigid
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open Cartier.Augmentation HomologicalComplex
variable {C : Type*} [Category C] [Abelian C] {S T : ShortComplex C}

def lower (a : S.X₂ ⟶ S.X₁) (b : S.X₃ ⟶ S.X₂) :
    ∀ i j : ℤ, (window S).X i ⟶ (window S).X j
  | .ofNat 1, .ofNat 0 => a
  | .ofNat 2, .ofNat 1 => b
  | _, _ => 0

def contraction (p : S ⟶ T) (u : T ⟶ S) (a : S.X₂ ⟶ S.X₁) (b : S.X₃ ⟶ S.X₂)
    (e₀ : 𝟙 _ = S.f ≫ a + p.τ₁ ≫ u.τ₁)
    (e₁ : 𝟙 _ = S.g ≫ b + a ≫ S.f + p.τ₂ ≫ u.τ₂)
    (e₂ : 𝟙 _ = b ≫ S.g + p.τ₃ ≫ u.τ₃) :
    Homotopy (𝟙 (window S)) (chain p ≫ chain u) where
  hom := lower (S := S) a b
  zero := by
    intro i j h
    unfold lower
    split
    · exact (h rfl).elim
    · exact (h rfl).elim
    · rfl
  comm := by
    intro i
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i+1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i-1) i from by
        change i - 1 + 1 = i; omega), HomologicalComplex.id_f, HomologicalComplex.comp_f]
    have d (n : ℤ) : (window S).d n (n+1) = Cartier.Augmentation.diff S n := CochainComplex.of_d _ _ _ n
    match i with
    | .ofNat 0 =>
      erw [d 0, show lower (S := S) a b 0 (0-1) = 0 from rfl, Limits.zero_comp, add_zero]
      exact e₀
    | .ofNat 1 =>
      erw [d 1, d 0]
      exact e₁
    | .ofNat 2 =>
      erw [d 1, show lower (S := S) a b (2+1) 2 = 0 from rfl, Limits.comp_zero, zero_add]
      exact e₂
    | .ofNat (_+3) | .negSucc _ => exact (isZero_zero C).eq_of_src _ _

theorem retract (p : S ⟶ T) (u : T ⟶ S) (h : u ≫ p = 𝟙 T) :
    chain u ≫ chain p = 𝟙 (window T) := by
  ext i
  match i with
  | .ofNat 0 => exact congrArg (fun x => ShortComplex.Hom.τ₁ x) h
  | .ofNat 1 => exact congrArg (fun x => ShortComplex.Hom.τ₂ x) h
  | .ofNat 2 => exact congrArg (fun x => ShortComplex.Hom.τ₃ x) h
  | .ofNat (_+3) | .negSucc _ => exact (isZero_zero C).eq_of_src _ _

def equivalence (p : S ⟶ T) (u : T ⟶ S) (h : u ≫ p = 𝟙 T)
    (H : Homotopy (𝟙 (window S)) (chain p ≫ chain u)) :
    HomotopyEquiv (window S) (window T) where
  hom := chain p
  inv := chain u
  homotopyHomInvId := H.symm
  homotopyInvHomId := Homotopy.ofEq (retract p u h)

end
end GLC1.ProjectiveLine.Rigid
