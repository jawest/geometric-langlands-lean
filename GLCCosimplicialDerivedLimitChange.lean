import GLCCosimplicialRightDerivedLimit
import GLCFaithfullyFlatComplex
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! Additive changes of coefficients commute with alternating coface complexes. -/
open CategoryTheory CategoryTheory.Limits Simplicial AlgebraicTopology

namespace GLCCofaceAdditiveChange
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
variable (F : C ⥤ D) [F.Additive]

local notation "up" => ComplexShape.up ℕ
local notation "W" => (CosimplicialObject.whiskering C D).obj F
local notation "AltC" => alternatingCofaceMapComplex C
local notation "AltD" => alternatingCofaceMapComplex D
local notation "MF" => F.mapHomologicalComplex up

theorem read_d (X : CosimplicialObject C) (n : ℕ) :
    F.map (((AltC).obj X).d n (n+1)) = ((AltD).obj ((W).obj X)).d n (n+1) := by
  change F.map ((AlternatingCofaceMapComplex.obj X).d n (n+1)) =
    (AlternatingCofaceMapComplex.obj ((W).obj X)).d n (n+1)
  unfold AlternatingCofaceMapComplex.obj
  simp only [CochainComplex.of_d, AlternatingCofaceMapComplex.objD, F.map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change F.map (((-1 : ℤ) ^ (i : ℕ)) • X.δ i) = ((-1 : ℤ) ^ (i : ℕ)) • F.map (X.δ i)
  exact F.map_zsmul

/-- The comparison on complexes is the identity in every cochain degree. -/
def component (X : CosimplicialObject C) : (MF).obj ((AltC).obj X) ≅ (AltD).obj ((W).obj X) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro i j (rfl : i+1=j)
    change 𝟙 _ ≫ ((AltD).obj ((W).obj X)).d i (i+1) =
      F.map (((AltC).obj X).d i (i+1)) ≫ 𝟙 _
    simpa only [Category.id_comp, Category.comp_id] using (read_d F X i).symm)

/-- The signed coface comparison is natural in the cosimplicial object. -/
def cofaceMapIso : AltC ⋙ MF ≅ W ⋙ AltD :=
  NatIso.ofComponents (component F) (by
    intro X Y f
    apply HomologicalComplex.hom_ext
    intro n
    change F.map (f.app ⦋n⦌) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (f.app ⦋n⦌)
    simp only [Category.comp_id, Category.id_comp])

/-- The homology comparison is the inverse of the canonical map for exact coefficients. -/
def homologyChange [CategoryWithHomology C] [CategoryWithHomology D]
    [F.PreservesHomology] (n : ℕ) :
    HomologicalComplex.homologyFunctor C up n ⋙ F ≅
      MF ⋙ HomologicalComplex.homologyFunctor D up n :=
  NatIso.ofComponents
    (fun K => ((K.sc n).mapHomologyIso F).symm)
    (fun f => ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor C up n).map f) F)

/-- Additive exact change of coefficients commutes with coface cohomology. -/
def cofaceHomologyChange [CategoryWithHomology C] [CategoryWithHomology D]
    [F.PreservesHomology] (n : ℕ) :
    (AltC ⋙ HomologicalComplex.homologyFunctor C up n) ⋙ F ≅
      W ⋙ (AltD ⋙ HomologicalComplex.homologyFunctor D up n) :=
  Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ (homologyChange F n) ≪≫
    (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (cofaceMapIso F) _ ≪≫
    Functor.associator _ _ _

end
end GLCCofaceAdditiveChange



namespace GLCCosimplicialDerivedLimitChange
open CategoryTheory CategoryTheory.Limits Simplicial
open GLCCosimplicialRightDerivedLimit GLCCosimplicialResolutionLimitComparison
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
variable (A B : Type u) [CommRing A] [CommRing B]
local instance : EnoughInjectives (SimplexCategory ⥤ ModuleCat.{u} A) :=
  GLCSimplexCofreeCochains.enoughInjectives (A := A)
local instance : EnoughInjectives (SimplexCategory ⥤ ModuleCat.{u} B) :=
  GLCSimplexCofreeCochains.enoughInjectives (A := B)

/-- Every additive homology-preserving change of module coefficients
commutes with all of the actual ordinary right-derived cosimplicial limits. -/
def derivedLimitChange (F : ModuleCat.{u} A ⥤ ModuleCat.{u} B)
    [F.Additive] [F.PreservesHomology] (n : ℕ) :
    (cosimplicialLim (R := A)).rightDerived n ⋙ F ≅
      (CosimplicialObject.whiskering (ModuleCat.{u} A) (ModuleCat.{u} B)).obj F ⋙
        (cosimplicialLim (R := B)).rightDerived n :=
  isoWhiskerRight (rightDerivedLimitNatIso (R := A) n) F ≪≫
    GLCCofaceAdditiveChange.cofaceHomologyChange F n ≪≫
    isoWhiskerLeft _ (rightDerivedLimitNatIso (R := B) n).symm

variable [Algebra A B]
attribute [local instance] GLCFaithfullyFlatComplex.standard_additive
attribute [local instance] GLCFaithfullyFlatComplex.standard_homology

/-- Flat scalar extension suffices; no faithfulness or preservation of
arbitrary products is assumed. -/
def flatDerivedLimitChange [Module.Flat A B] (n : ℕ) :
    (cosimplicialLim (R := A)).rightDerived n ⋙
      GLCFaithfullyFlatComplex.standardExtension A B ≅
    (CosimplicialObject.whiskering (ModuleCat.{u} A) (ModuleCat.{u} B)).obj
      (GLCFaithfullyFlatComplex.standardExtension A B) ⋙
      (cosimplicialLim (R := B)).rightDerived n :=
  derivedLimitChange A B (GLCFaithfullyFlatComplex.standardExtension A B) n

end
end GLCCosimplicialDerivedLimitChange
