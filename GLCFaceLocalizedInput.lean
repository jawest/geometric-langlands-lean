import GLCFaceRecoveryNaturality

open CategoryTheory
namespace GLCFaceLocalizedInput
open GLCAmitsurCohomologyRows GLCAmitsurTotalNaturality GLCAmitsurEffectiveTotal
open GLCAmitsurStrictLocalization GLCAmitsurCanonicalFunctor
open GLCFaceConcreteRecovery GLCFaceRecoverDiagram GLCFaceRecoveredObject GLCFaceRecoveryNaturality
universe u v
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns

private theorem span_natural {C : Type u} [Category.{v} C] {W W' X X' Y Y' : C}
    (a : W ⟶ X) [IsIso a] (b : W ⟶ Y) (a' : W' ⟶ X') [IsIso a'] (b' : W' ⟶ Y')
    (m : W ⟶ W') (f : X ⟶ X') (g : Y ⟶ Y')
    (h₁ : m ≫ a' = a ≫ f) (h₂ : m ≫ b' = b ≫ g) :
    f ≫ inv a' ≫ b' = (inv a ≫ b) ≫ g := by
  apply (cancel_epi a).mp
  rw [← Category.assoc, ← h₁, Category.assoc, IsIso.hom_inv_id_assoc, h₂,
    Category.assoc, IsIso.hom_inv_id_assoc]

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
open GLCSimplexFaces

/-- If the input morphism is compatible with the all-faces presentations,
the recovered isomorphisms satisfy the actual naturality square in the
ordinary localization. This is not an assertion about homotopy-coherent data. -/
theorem recovered_natural {D E : Strict A B} (f : D ⟶ E)
    (S : FacesModel D.obj) (R : FacesModel E.obj)
    (η : S.X ⟶ R.X)
    (hη : ∀ p : ℕ, (show D.obj ⟶ E.obj from f).comp p ≫ (R.identify p).hom =
      (S.identify p).hom ≫ η.app (level p)) :
    (strictWeak A B).Q.map f ≫ (recoveredFacesIso E R).hom =
      (recoveredFacesIso D S).hom ≫
        (strictWeak A B).Q.map ((strictCanonical A B).map (totalMap (show D.obj ⟶ E.obj from f))) := by
  let DS := concreteRecovery S D.property
  let ER := concreteRecovery R E.property
  let P : Strict A B := ⟨DS.middle, DS.middle_cartesian⟩
  let N : Strict A B := ⟨ER.middle, ER.middle_cartesian⟩
  let x : P ⟶ D := DS.toOriginal
  let y : P ⟶ (strictCanonical A B).obj (total D.obj) := DS.toCanonical
  let x' : N ⟶ E := ER.toOriginal
  let y' : N ⟶ (strictCanonical A B).obj (total E.obj) := ER.toCanonical
  let m : P ⟶ N := middleComparison S R (show D.obj ⟶ E.obj from f) D.property E.property
  let g := (strictCanonical A B).map (totalMap (show D.obj ⟶ E.obj from f))
  let Q := (strictWeak A B).Q
  letI : IsIso (Q.map x) := (strictWeak A B).Q_inverts _ (DS.original_quasiIso 0)
  letI : IsIso (Q.map x') := (strictWeak A B).Q_inverts _ (ER.original_quasiIso 0)
  have h₁ : m ≫ x' = x ≫ f := toOriginal_natural S R (show D.obj ⟶ E.obj from f) η hη D.property E.property
  have h₂ : m ≫ y' = y ≫ g := toCanonical_natural S R (show D.obj ⟶ E.obj from f) D.property E.property
  have h₁' : Q.map m ≫ Q.map x' = Q.map x ≫ Q.map f := by rw [← Functor.map_comp, ← Functor.map_comp, h₁]
  have h₂' : Q.map m ≫ Q.map y' = Q.map y ≫ Q.map g := by rw [← Functor.map_comp, ← Functor.map_comp, h₂]
  change Q.map f ≫ inv (Q.map x') ≫ Q.map y' = (inv (Q.map x) ≫ Q.map y) ≫ Q.map g
  exact span_natural (Q.map x) (Q.map y) (Q.map x') (Q.map y') (Q.map m) (Q.map f) (Q.map g) h₁' h₂'

end
end GLCFaceLocalizedInput
