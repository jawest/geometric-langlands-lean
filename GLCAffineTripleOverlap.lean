import GLCAffineOverlapScheme

/-! The affine triple overlap and its three pair projections. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open Algebra.TensorProduct (includeLeft includeLeftRingHom includeRight)
open GLCAffineOverlapScheme
namespace GLCAffineTripleOverlap
noncomputable section
universe u
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 300000
local notation "C" => (B ⊗[A] B)
local notation "T" => (C ⊗[A] B)

/-- Algebra map for the projection onto factors one and two. -/
def ring₁₂ : C →ₐ[A] T := includeLeft

/-- Algebra map for the projection onto factors one and three. -/
def ring₁₃ : C →ₐ[A] T := Algebra.TensorProduct.map includeLeft (AlgHom.id A B)

/-- Algebra map for the projection onto factors two and three. -/
def ring₂₃ : C →ₐ[A] T := Algebra.TensorProduct.map includeRight (AlgHom.id A B)

theorem ring₁₂_tmul (b c : B) : ring₁₂ A B (b ⊗ₜ[A] c) = (b ⊗ₜ[A] c) ⊗ₜ[A] (1 : B) := rfl
theorem ring₁₃_tmul (b c : B) : ring₁₃ A B (b ⊗ₜ[A] c) = (b ⊗ₜ[A] (1 : B)) ⊗ₜ[A] c := rfl
theorem ring₂₃_tmul (b c : B) : ring₂₃ A B (b ⊗ₜ[A] c) = ((1 : B) ⊗ₜ[A] b) ⊗ₜ[A] c := rfl

def pair₁₂ : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of C) :=
  Spec.map (CommRingCat.ofHom (ring₁₂ A B).toRingHom)
def pair₁₃ : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of C) :=
  Spec.map (CommRingCat.ofHom (ring₁₃ A B).toRingHom)
def pair₂₃ : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of C) :=
  Spec.map (CommRingCat.ofHom (ring₂₃ A B).toRingHom)

/-- Third point of a triple, given by the outer right tensor inclusion. -/
def point₃ : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom (includeRight : B →ₐ[A] T).toRingHom)

theorem pair₁₃_first : pair₁₃ A B ≫ first A B = pair₁₂ A B ≫ first A B := by
  unfold pair₁₃ pair₁₂ first
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

theorem pair₂₃_first : pair₂₃ A B ≫ first A B = pair₁₂ A B ≫ second A B := by
  unfold pair₂₃ pair₁₂ first second
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

theorem pair₁₃_second : pair₁₃ A B ≫ second A B = point₃ A B := by
  unfold pair₁₃ second point₃
  rw [← Spec.map_comp]
  congr 1

theorem pair₂₃_second : pair₂₃ A B ≫ second A B = point₃ A B := by
  unfold pair₂₃ second point₃
  rw [← Spec.map_comp]
  congr 1

private theorem first_cover :
    first A B ≫ cover A B = Spec.map (CommRingCat.ofHom (algebraMap A C)) := by
  unfold first cover
  rw [← Spec.map_comp]
  congr 1

/-- The triple model is the actual fiber product of the double overlap
and the cover over the affine base. -/
theorem triple_isPullback :
    IsPullback (pair₁₂ A B) (point₃ A B) (first A B ≫ cover A B) (cover A B) := by
  rw [first_cover]
  exact isPullback_Spec_map_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A C B)

/-- The tensor model identified with the chosen categorical fiber product. -/
def tripleIso :
    Spec (CommRingCat.of T) ≅ pullback (first A B ≫ cover A B) (cover A B) :=
  (triple_isPullback A B).isoPullback

theorem tripleIso_hom_fst :
    (tripleIso A B).hom ≫ pullback.fst _ _ = pair₁₂ A B :=
  (triple_isPullback A B).isoPullback_hom_fst

theorem tripleIso_hom_snd :
    (tripleIso A B).hom ≫ pullback.snd _ _ = point₃ A B :=
  (triple_isPullback A B).isoPullback_hom_snd

end
end GLCAffineTripleOverlap
