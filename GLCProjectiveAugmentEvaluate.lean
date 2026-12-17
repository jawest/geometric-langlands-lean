import GLCProjectiveAugmentWindow
import Mathlib.Algebra.Homology.Additive

/-! Evaluate the bounded complex degreewise, including the zero terms outside the three displayed degrees. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Augmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open scoped ZeroObject
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (E : C ⥤ D) [E.PreservesZeroMorphisms] {S : ShortComplex C} {T : ShortComplex D}

def evaluateAt (e : S.map E ≅ T) : ∀ i : ℤ, E.obj (term S i) ≅ term T i
  | .ofNat 0 => ShortComplex.π₁.mapIso e
  | .ofNat 1 => ShortComplex.π₂.mapIso e
  | .ofNat 2 => ShortComplex.π₃.mapIso e
  | .ofNat (_+3) | .negSucc _ => (E.map_isZero (isZero_zero C)).iso (isZero_zero D)

def evaluate (e : S.map E ≅ T) : (E.mapHomologicalComplex (ComplexShape.up ℤ)).obj (window S) ≅ window T :=
  HomologicalComplex.Hom.isoOfComponents (evaluateAt E e) (by
    intro i j h
    change i+1 = j at h
    subst j
    change _ ≫ (window T).d i (i+1) = E.map ((window S).d i (i+1)) ≫ _
    have d (P : ShortComplex C) : (window P).d i (i+1) = diff P i := CochainComplex.of_d _ _ _ i
    have d' : (window T).d i (i+1) = diff T i := CochainComplex.of_d _ _ _ i
    rw [d, d']
    match i with
    | .ofNat 0 => exact e.hom.comm₁₂
    | .ofNat 1 => exact e.hom.comm₂₃
    | .ofNat (_+2) | .negSucc _ =>
      change _ ≫ 0 = E.map 0 ≫ _
      rw [Limits.comp_zero, E.map_zero, Limits.zero_comp])

end
end GLC1.ProjectiveLine.Cartier.Augmentation
