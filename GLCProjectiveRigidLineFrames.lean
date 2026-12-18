import GLCProjectiveRigidLineScalar

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.RigidLine
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective Cartier.Direct
variable {k : Type u} [Field k]
local notation:max "𝒪" X:max => SheafOfModules.unit (Scheme.ringCatSheaf X)

/-! Pullbacks of frames along composite morphisms and detection on a section. -/

variable {X Y Z : Scheme.{u}} {S : Z.Modules}
    (j : Y ⟶ Z) (p : X ⟶ Y) (w : X ⟶ Z) (h : p ≫ j = w)

theorem restrict_inj (hj : Function.Injective j.appTop) :
    Function.Injective (restrict (S := S) j) := by
  intro e f h
  apply (ratio_eq e f).mp
  apply Units.ext
  apply hj
  rw [← ratio_restrict, h, (ratio_eq _ _).mpr rfl, Units.val_one, Units.val_one, map_one]

theorem restrict_onto (e : S ≅ 𝒪 Z) (s : Z ⟶ Y) (hs : j ≫ s = 𝟙 _) :
    Function.Surjective (restrict (S := S) j) := by
  intro t
  let u := ratioOf (restrict j e) t
  refine ⟨e ≪≫ scalar (Units.map s.appTop.hom.toMonoidHom u),?_⟩
  apply ratio_inj (restrict j e)
  apply Units.ext
  rw [ratio_restrict, ratio_post]
  change (s.appTop ≫ j.appTop) u.val = u.val
  rw [← Scheme.comp_appTop, hs]
  rfl

def via (t : (pull j).obj S ≅ 𝒪 Y) : (pull w).obj S ≅ 𝒪 X :=
  Charts.onOverlap j p w h t ≪≫ pullUnitIso p

include h in
theorem via_restrict (e : S ≅ 𝒪 Z) :
    via j p w h (restrict j e) = restrict w e := by
  apply Iso.ext
  apply ((schemeAdj w).homEquiv _ _).injective
  unfold via
  rw [Iso.trans_hom, Infer.trans, pullUnitIso_transpose]
  have eq (f : X ⟶ Z) : (schemeAdj f).homEquiv _ _ (restrict f e).hom =
      e.hom ≫ toPushUnit f := by
    unfold restrict
    rw [Iso.trans_hom, Functor.mapIso_hom, Adjunction.homEquiv_naturality_left, pullUnitIso_transpose]
  rw [eq]
  unfold restrict
  rw [Iso.trans_hom, Functor.mapIso_hom, Adjunction.homEquiv_naturality_left, pullUnitIso_transpose]
  exact (Category.assoc _ _ _).trans (congrArg (fun a => e.hom ≫ a) (Infer.units j p w h))

include h in
theorem via_inj (hp : Function.Injective p.appTop) :
    Function.Injective (via (S := S) j p w h) := by
  subst w
  intro e f he
  apply restrict_inj p hp
  apply Iso.ext
  apply (cancel_epi ((pullCompIso p j).app S).inv).mp
  have g := congrArg Iso.hom he
  simp only [via, Charts.onOverlap, Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp,
    Iso.symm_hom, Functor.mapIso_hom, Category.assoc] at g
  exact g

end
end GLC1.ProjectiveLine.RigidLine
