import GLCAmitsurTotalDetect

/-! Strict cartesian diagrams localized at vertex quasi-isomorphisms, and their totalization. -/
open CategoryTheory
namespace GLCAmitsurStrictLocalization
open GLCAmitsurCohomologyRows GLCAmitsurCanonicalFunctor
  GLCAmitsurTotalNaturality GLCAmitsurTotalDetect
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable [Module.FaithfullyFlat A B]
attribute [local instance] GLCAmitsurTotal.upNatSigns

abbrev Strict := (Cartesian (A := A) (B := B)).FullSubcategory
abbrev baseWeak := HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℕ)
abbrev strictWeak : MorphismProperty (Strict A B) :=
  fun _ _ f => QuasiIso (stageMap f 0)
abbrev strictTotal : Strict A B ⥤ Complex A :=
  ((Cartesian (A := A) (B := B)).ι) ⋙ totalFunctor
abbrev strictCanonical : Complex A ⥤ Strict A B := GLCAmitsurCanonicalFunctor.canonical

theorem strictTotal_quasiIso_iff {X Y : Strict A B} (f : X ⟶ Y) :
    baseWeak A ((strictTotal A B).map f) ↔ strictWeak A B f :=
  totalMap_quasiIso_iff_vertex X.property Y.property f

theorem strictCanonical_quasiIso_iff {X Y : Complex A} (f : X ⟶ Y) :
    strictWeak A B ((strictCanonical A B).map f) ↔ baseWeak A f :=
  (strictTotal_quasiIso_iff A B ((strictCanonical A B).map f)).symm.trans
    (totalMap_canonical_quasiIso_iff (B := B) f)

/-- The actual totalization descends through the vertex localization. -/
def localizedTotal : (strictWeak A B).Localization ⥤ (baseWeak A).Localization :=
  Localization.lift (strictTotal A B ⋙ (baseWeak A).Q)
    (fun _ _ f hf => (baseWeak A).Q_inverts _ ((strictTotal_quasiIso_iff A B f).mpr hf))
    (strictWeak A B).Q

/-- The canonical diagram descends through the ordinary connective quasi-isomorphisms. -/
def localizedCanonical : (baseWeak A).Localization ⥤ (strictWeak A B).Localization :=
  Localization.lift (strictCanonical A B ⋙ (strictWeak A B).Q)
    (fun _ _ f hf => (strictWeak A B).Q_inverts _ ((strictCanonical_quasiIso_iff A B f).mpr hf))
    (baseWeak A).Q

/-- The localized canonical diagram followed by totalization is the identity.
This is a one-sided comparison; it is not a descent equivalence. -/
def localizedRetract :
    𝟭 ((baseWeak A).Localization) ≅ localizedCanonical A B ⋙ localizedTotal A B := by
  let L := (baseWeak A).Q
  let Q := (strictWeak A B).Q
  let C := strictCanonical A B
  let T := strictTotal A B
  let C' := localizedCanonical A B
  let T' := localizedTotal A B
  let eC : L ⋙ C' ≅ C ⋙ Q := Localization.fac (C ⋙ Q) _ L
  let eT : Q ⋙ T' ≅ T ⋙ L := Localization.fac (T ⋙ L) _ Q
  let e : L ⋙ (C' ⋙ T') ≅ (C ⋙ T) ⋙ L :=
    (Functor.associator L C' T').symm ≪≫ isoWhiskerRight eC T' ≪≫
      Functor.associator C Q T' ≪≫ isoWhiskerLeft C eT ≪≫ (Functor.associator C T L).symm
  letI : Localization.Lifting L (baseWeak A) ((C ⋙ T) ⋙ L) (C' ⋙ T') := ⟨e⟩
  let unitIso : L ≅ (C ⋙ T) ⋙ L := NatIso.ofComponents (fun X => by
    let f := GLCAmitsurCanonicalUnit.unit (B := B) X
    haveI : IsIso (L.map f) :=
      (baseWeak A).Q_inverts f (GLCAmitsurCanonicalUnit.unit_quasiIso (B := B) X)
    exact asIso (L.map f)) (fun {X Y} f => by
      change L.map f ≫ L.map (GLCAmitsurCanonicalUnit.unit (B := B) Y) =
        L.map (GLCAmitsurCanonicalUnit.unit (B := B) X) ≫
          L.map (totalMap (canonicalMap (B := B) f))
      rw [← Functor.map_comp, ← Functor.map_comp, unit_natural])
  exact Localization.liftNatIso L (baseWeak A) L ((C ⋙ T) ⋙ L) _ _ unitIso

end
end GLCAmitsurStrictLocalization
