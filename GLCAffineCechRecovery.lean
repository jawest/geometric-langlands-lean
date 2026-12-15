import GLCAffineCechMap

/-! Recovery of an associated sheaf from the invariants of a flat coaction datum. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct Opposite TopologicalSpace
open GLCSchemeModulePullback GLCAffineTildeFunctor GLCAffinePullbackNatural
open GLCAffineTildeHomUnique GLCAmitsurCoaction GLCAmitsurEffective GLCAmitsurRoundTrip

namespace GLCAffineCechRecovery
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 200000
set_option quotPrecheck false

private theorem transfer {C : Type u} {E : Type v} {H : Type w}
    [Category C] [Category E] [Category H] {F : C ⥤ H} {G : C ⥤ E} {T : E ⥤ H}
    (n : F ≅ G ⋙ T) {X Y : C} {P Q : E} (i : G.obj X ≅ P) (j : G.obj Y ≅ Q)
    (a : X ⟶ Y) (b : P ⟶ Q) (h : G.map a ≫ j.hom = i.hom ≫ b) :
    F.map a ≫ (n.app Y ≪≫ T.mapIso j).hom =
      (n.app X ≪≫ T.mapIso i).hom ≫ T.map b := by
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Category.assoc, n.hom.naturality a]
  simp only [Functor.comp_map, Category.assoc, ← T.map_comp, h]

private theorem undo {C : Type u} [Category.{v} C] {X Y Z : C} (a : X ≅ Y) (b : Y ≅ Z) :
    a.inv ≫ (a ≪≫ b).hom = b.hom := by
  rw [Iso.trans_hom, Iso.inv_hom_id_assoc]

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (P : ModuleCat.{u} B) [Module A P] [IsScalarTower A B P] (D : Datum A B P)

/-- The invariant equalizer, as a module on the base. -/
def invariantModule : ModuleCat.{u} A := ModuleCat.of A (invariants A B P D)

local notation "sMap" => Spec.map (CommRingCat.ofHom (algebraMap A B))
local notation "I" => invariantModule A B P D
local notation "E" => GLCAffineLocalizedBaseChange.Over (S := B) I
local notation "pullIso" => pullToTensorNatIso (R := A) (S := B)

section Recovery
variable [Module.Flat A B]

/-- Flatness suffices to recover the given associated sheaf by actual pullback. -/
def recoverIso : (pull sMap).obj (tilde I) ≅ tilde P :=
  (pullIso).app I ≪≫ (tildeFunctor B).mapIso (recover A B P D).toModuleIso

/-- In the tensor coordinates on the pullback, a numerator b ⊗ p is sent
to the section with numerator b • p, over every open of Spec B. -/
theorem recover_numerator (U : Opens (PrimeSpectrum.Top B)) (b : B)
    (p : invariants A B P D) :
    (recoverIso A B P D).hom.val.app (op U)
      (((pullIso).app I).inv.val.app (op U) (numerator E U (b ⊗ₜ[A] p))) =
        numerator P U (b • p.val) := by
  have h := undo ((pullIso).app I) ((tildeFunctor B).mapIso (recover A B P D).toModuleIso)
  exact (congrArg (fun g => g.val.app (op U) (numerator E U (b ⊗ₜ[A] p))) h).trans
    (sheafIso_const (M := E) (N := P) (recover A B P D) U
      (b ⊗ₜ[A] p) 1 (fun _ _ => Submonoid.one_mem _))

variable {P D} {Q : ModuleCat.{u} B} [Module A Q] [IsScalarTower A B Q]
variable {D' : Datum A B Q}

private theorem recover_square (f : P ⟶ Q) (hf : Preserves A B D D' f.hom) :
    (tensorFunctor A B).map (ModuleCat.ofHom (X := I) (Y := invariantModule A B Q D')
      (mapInvariants A B f.hom hf)) ≫ (recover A B Q D').toModuleIso.hom =
      (recover A B P D).toModuleIso.hom ≫ f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact recover_natural A B f.hom hf

/-- A map of coactions commutes with recovery on the actual pullback sheaves. -/
theorem recoverIso_natural (f : P ⟶ Q) (hf : Preserves A B D D' f.hom) :
    (pull sMap).map ((tildeFunctor A).map (ModuleCat.ofHom (X := I)
      (Y := invariantModule A B Q D') (mapInvariants A B f.hom hf))) ≫
        (recoverIso A B Q D').hom =
      (recoverIso A B P D).hom ≫ (tildeFunctor B).map f :=
  transfer (X := I) (Y := invariantModule A B Q D') pullIso (recover A B P D).toModuleIso
    (recover A B Q D').toModuleIso _ f (recover_square A B f hf)

end Recovery

open GLCAffineOverlapScheme GLCAffineCechSheaf

private theorem transport_recovery {C : Type u} {H : Type v} [Category C] [Category H]
    (L R : C ⥤ H) {X Y Z : C} (i : X ≅ Y) (j : Y ≅ Z)
    (u : L.obj Y ≅ R.obj Y) (v : L.obj Z ≅ R.obj Z)
    (h : L.map j.hom ≫ v.hom = u.hom ≫ R.map j.hom) :
    L.mapIso (i ≪≫ j) ≪≫ v =
      (L.mapIso i ≪≫ u ≪≫ (R.mapIso i).symm) ≪≫ R.mapIso (i ≪≫ j) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.mapIso_inv,
    Functor.map_comp, Category.assoc, h, Iso.map_inv_hom_id_assoc]

local notation "L" => pull (first A B)
local notation "R₂" => pull (second A B)
local notation "IM" => ModuleCat.of B (B ⊗[A] (invariants A B P D))
local notation "IC" => canonical A B (invariants A B P D)

/-- On the pullback of the invariant sheaf, use the canonical scalar-extension
coaction in the tensor coordinates supplied by the affine pullback comparison. -/
def invariantTransition :
    (L).obj ((pull sMap).obj (tilde I)) ≅ (R₂).obj ((pull sMap).obj (tilde I)) :=
  (L).mapIso ((pullIso).app I) ≪≫ cechSheafIso A B IM IC ≪≫
    ((R₂).mapIso ((pullIso).app I)).symm

/-- Recovery intertwines the transported canonical coaction and the original
datum on the actual affine double overlap. -/
theorem recoverIso_overlap [Module.Flat A B] :
    (L).mapIso (recoverIso A B P D) ≪≫ cechSheafIso A B P D =
      invariantTransition A B P D ≪≫ (R₂).mapIso (recoverIso A B P D) := by
  have h := cechSheafIso_natural A B (P := IM) (Q := P) (D := IC) (D' := D)
    (recover A B P D).toModuleIso.hom (recover_compatible A B P D)
  exact transport_recovery L R₂ ((pullIso).app I)
    ((tildeFunctor B).mapIso (recover A B P D).toModuleIso)
    (cechSheafIso A B IM IC) (cechSheafIso A B P D) h

end
end GLCAffineCechRecovery
