import GLCAmitsurFacesPresentation
import GLCFacePresentedLocalization

/-! A two-sided equivalence of **ordinary** localizations of strict
nonnegative data. No homotopy-coherent or unbounded claim. -/
open CategoryTheory
namespace GLCAmitsurPresentedEquivalence
open GLCAmitsurCohomologyRows GLCAmitsurTotalNaturality GLCAmitsurStrictLocalization
open GLCFaceConcreteRecovery GLCFaceRecoveredObject GLCFacePresentedLocalization
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

def facesModel (D : Diagram A B) : FacesModel D where
  X := GLCAmitsurFacesPresentation.faces D
  identify _ := Iso.refl _
  face_comm p i := by
    rw [GLCAmitsurFacesPresentation.faces_generator]
    simp

variable (A B) [Module.FaithfullyFlat A B]

/-- After localization the canonical diagram on the total is naturally
isomorphic to the original strict datum. -/
def localizedOpposite :
    𝟭 ((strictWeak A B).Localization) ≅ localizedTotal A B ⋙ localizedCanonical A B := by
  let Q := (strictWeak A B).Q
  let L := (baseWeak A).Q
  let T := strictTotal A B
  let C := strictCanonical A B
  let T' := localizedTotal A B
  let C' := localizedCanonical A B
  let eT : Q ⋙ T' ≅ T ⋙ L := Localization.fac (T ⋙ L) _ Q
  let eC : L ⋙ C' ≅ C ⋙ Q := Localization.fac (C ⋙ Q) _ L
  let e : Q ⋙ (T' ⋙ C') ≅ (T ⋙ C) ⋙ Q :=
    (Functor.associator Q T' C').symm ≪≫ isoWhiskerRight eT C' ≪≫
      Functor.associator T L C' ≪≫ isoWhiskerLeft T eC ≪≫ (Functor.associator T C Q).symm
  letI : Localization.Lifting Q (strictWeak A B) ((T ⋙ C) ⋙ Q) (T' ⋙ C') := ⟨e⟩
  let e0 : Q ≅ (T ⋙ C) ⋙ Q :=
    NatIso.ofComponents (fun D => recoveredFacesIso D (facesModel D.obj)) (fun {_ _} f =>
      presented_recovered_natural f (facesModel _) (facesModel _))
  exact Localization.liftNatIso Q (strictWeak A B) Q ((T ⋙ C) ⋙ Q) _ _ e0

/-- The canonical-diagram functor and totalization give an equivalence of
the two specified ordinary localizations. -/
def ordinaryEquivalence : (baseWeak A).Localization ≌ (strictWeak A B).Localization :=
  CategoryTheory.Equivalence.mk (localizedCanonical A B) (localizedTotal A B)
    (localizedRetract A B) (localizedOpposite A B).symm

end
end GLCAmitsurPresentedEquivalence
