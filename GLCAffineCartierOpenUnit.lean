import GLCOpenModuleCriterion

/-!
# The unit on opens inside an open immersion

Restriction can be computed on image opens, using the inverse ring maps
of the immersion. The open-module criterion identifies this description
with the left adjoint, without a freeness hypothesis.
-/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open GLCSchemeModulePullback GLCSchemeModuleComposition
namespace GLCAffineCartier.Geometry
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

local instance image_continuous :
    j.opensFunctor.IsContinuous (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) :=
  j.isOpenEmbedding.functor_isContinuous

private def imageRing : X.ringCatSheaf ⟶
    (j.opensFunctor.sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj Y.ringCatSheaf :=
  ⟨whiskerRight (show X.presheaf ⟶ j.opensFunctor.op ⋙ Y.presheaf from
    { app := fun U => (j.appIso U.unop).inv
      naturality := fun _ _ i => j.appIso_inv_naturality i }) (forget₂ CommRingCat RingCat)⟩

variable (M : Y.Modules)
private abbrev onImage : X.Modules := (SheafOfModules.pushforward (imageRing j)).obj M
local notation "N" => onImage j M

private def cut (U : Y.Opens) : (j ''ᵁ j ⁻¹ᵁ U) ⟶ U :=
  homOfLE (Set.image_preimage_subset j.base U.1)

private def restrictImage : M ⟶ (push j).obj N := by
  let r (U : Y.Opens) : M.val.obj (op U) ⟶ ((push j).obj N).val.obj (op U) :=
    ModuleCat.ofHom (X := M.val.obj (op U)) (Y := ((push j).obj N).val.obj (op U))
      (show M.val.obj (op U) →ₗ[_] ((push j).obj N).val.obj (op U) from {
      toFun := fun x => M.val.map (cut j U).op x
      map_add' := fun x y => map_add (M.val.map (cut j U).op).hom x y
      map_smul' := by
        intro a x
        have h := M.val.map_smul (cut j U).op a x
        have hr := CategoryTheory.congr_fun (j.app_appIso_inv U) a
        exact h.trans (congrArg (fun t : Γ(Y, j ''ᵁ j ⁻¹ᵁ U) =>
          t • M.val.map (cut j U).op x) hr.symm) })
  refine ⟨{ app := fun U => r U.unop, naturality := ?_ }⟩
  intro U V i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let l := j.opensFunctor.op.map ((Opens.map j.base).op.map i)
  have eq : i ≫ (cut j V.unop).op = (cut j U.unop).op ≫ l := Subsingleton.elim _ _
  have h := M.val.congr_map_apply eq x
  simp only [PresheafOfModules.map_comp] at h
  exact h

private theorem image_bijective (U : Y.Opens) (hu : U ≤ j.opensRange) :
    Function.Bijective ((restrictImage j M).val.app (op U)) := by
  have aux {V : Y.Opens} (i : V ⟶ U) (h : V = U) : Function.Bijective (M.val.map i.op) := by
    subst V
    rw [show i.op = 𝟙 _ from Subsingleton.elim _ _, M.val.map_id]
    exact Function.bijective_id
  exact aux (cut j U) ((j.image_preimage_eq_opensRange_inter U).trans (inf_eq_right.mpr hu))

theorem unit_bijective (U : Y.Opens) (hu : U ≤ j.opensRange) :
    Function.Bijective (((schemeAdj j).unit.app M).val.app (op U)) := by
  let a := restrictImage j M
  letI := GLCOpenModuleCriterion.isIso_adjoint j a (image_bijective j M)
  let d := asIso (((schemeAdj j).homEquiv M N).symm a)
  have hd : (schemeAdj j).unit.app M ≫ (push j).map d.hom = a :=
    ((schemeAdj j).homEquiv_unit _ _ d.hom).symm.trans (Equiv.apply_symm_apply _ _)
  have hb := ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation.{u} Y.ringCatSheaf (op U)).mapIso ((push j).mapIso d)).hom
  apply (Function.Bijective.of_comp_iff' hb _).mp
  change Function.Bijective (((schemeAdj j).unit.app M ≫ (push j).map d.hom).val.app (op U))
  rw [hd]
  exact image_bijective j M U hu

end
end GLCAffineCartier.Geometry
