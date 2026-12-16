import GLCAffineCartierPatchMaps

/-! A sheaf morphism that is bijective on a downward closed cover is an isomorphism. -/

open CategoryTheory Opposite AlgebraicGeometry
namespace GLCAffineCartier.Signed
open Regular Forms
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable {Z : Scheme.{u}} {M N : Z.Modules}

theorem patch_iso (P : Patches Z) (f : M ⟶ N)
    (h : ∀ U, P.small U → Function.Bijective (f.val.app (op U))) : IsIso f := by
  let e (U : Z.Opens) (hu : P.small U) : Sec M U ≃ₗ[Γ(Z, U)] Sec N U :=
    LinearEquiv.ofBijective (f.val.app (op U)).hom (h U hu)
  let L (U : Z.Opens) (hu : P.small U) := (e U hu).symm.toLinearMap
  have left (U : Z.Opens) (hu : P.small U) (x : Sec M U) :
      L U hu (f.val.app (op U) x) = x := (e U hu).symm_apply_apply x
  have right (U : Z.Opens) (hu : P.small U) (x : Sec N U) :
      f.val.app (op U) (L U hu x) = x := (e U hu).apply_symm_apply x
  have nat {U V : Z.Opens} (i : V ⟶ U) (hu : P.small U) (hv : P.small V)
      (x : Sec N U) : M.val.map i.op (L U hu x) = L V hv (N.val.map i.op x) := by
    apply (h V hv).1
    rw [PresheafOfModules.naturality_apply, right U hu, right V hv]
  let g := P.morphism L nat
  have hg (U : Z.Opens) (hu : P.small U) (x : Sec N U) :
      g.val.app (op U) x = L U hu x := P.on_patch L nat U hu x
  refine ⟨g, ?_, ?_⟩
  · apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    rintro ⟨U⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change g.val.app (op U) (f.val.app (op U) x) = x
    apply P.detect (N := M) (U := U)
    intro V i hv
    rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply, hg V hv,
      left V hv]
  · apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    rintro ⟨U⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change f.val.app (op U) (g.val.app (op U) x) = x
    apply P.detect (N := N) (U := U)
    intro V i hv
    rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply, hg V hv,
      right V hv]

theorem bijective_of_projection {L : Z.Modules} (f : M ⟶ N) (g : N ⟶ L) (U : Z.Opens)
    (hg : Function.Bijective (g.val.app (op U)))
    (hfg : Function.Bijective ((f ≫ g).val.app (op U))) :
    Function.Bijective (f.val.app (op U)) := by
  refine ⟨fun _ _ h => hfg.1 (congrArg (g.val.app (op U)) h), ?_⟩
  intro y
  obtain ⟨x, hx⟩ := hfg.2 (g.val.app (op U) y)
  exact ⟨x, hg.1 hx⟩

theorem bijective_post {L : Z.Modules} (f : M ⟶ N) (g : N ≅ L) (U : Z.Opens)
    (hf : Function.Bijective (f.val.app (op U))) :
    Function.Bijective ((f ≫ g.hom).val.app (op U)) :=
  (ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation.{u} Z.ringCatSheaf (op U)).mapIso g).hom).comp hf

end
end GLCAffineCartier.Signed
