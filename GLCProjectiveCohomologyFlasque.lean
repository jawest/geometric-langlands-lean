import GLCProjectiveCohomologySections
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-! Injective abelian sheaves have surjective restriction maps. Use sheafified free abelian representables. -/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace GLC1.ProjectiveLine.Cohomology
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

variable {X : TopCat.{u}}
open CategoryTheory.Functor
local notation "J" => Opens.grothendieckTopology X

abbrev Sec (F : Ab X) (U : Opens X) := ↑(F.val.obj (op U))

def sectionTest (U : Opens X) : Ab X :=
  (presheafToSheaf J AddCommGrp.{u}).obj (yoneda.obj U ⋙ AddCommGrp.free)

def restrictTest {U V : Opens X} (i : V ⟶ U) : sectionTest V ⟶ sectionTest U :=
  (presheafToSheaf J AddCommGrp.{u}).map (whiskerRight (yoneda.map i) AddCommGrp.free)

instance test_mono {U V : Opens X} (i : V ⟶ U) : Mono (restrictTest i) := by
  haveI h : Mono (whiskerRight (yoneda.map i) AddCommGrp.free) := by
    apply NatTrans.mono_of_mono_app
  exact preserves_mono_of_preservesLimit _ _

def represent (U : Opens X) (F : Ab X) : (sectionTest U ⟶ F) ≃ Sec F U :=
  ((sheafificationAdjunction J AddCommGrp.{u}).homEquiv _ _).trans
    (((Adjunction.whiskerRight (Opens X)ᵒᵖ AddCommGrp.adj).homEquiv _ _).trans yonedaEquiv)

theorem represent_res {U V : Opens X} (i : V ⟶ U) {F : Ab X} (f : sectionTest U ⟶ F) :
    F.val.map i.op (represent U F f) = represent V F (restrictTest i ≫ f) := by
  let a := sheafificationAdjunction J AddCommGrp.{u}
  let b := Adjunction.whiskerRight (Opens X)ᵒᵖ AddCommGrp.adj
  let g := a.homEquiv (yoneda.obj U ⋙ AddCommGrp.free) F f
  let l := b.homEquiv (yoneda.obj U) F.val g
  have e := (b.homEquiv_naturality_left (yoneda.map i) g).symm.trans
    (congrArg (b.homEquiv (yoneda.obj V) F.val)
      (a.homEquiv_naturality_left (whiskerRight (yoneda.map i) AddCommGrp.free) f).symm)
  exact (yonedaEquiv_naturality l i).trans (congrArg yonedaEquiv e)

theorem injective_res (F : Ab X) [Injective F] {U V : Opens X} (i : V ⟶ U) :
    Function.Surjective (F.val.map i.op) := by
  intro x
  refine ⟨represent U F (Injective.factorThru ((represent V F).symm x) (restrictTest i)), ?_⟩
  rw [represent_res, Injective.comp_factorThru, Equiv.apply_symm_apply]

end
end GLC1.ProjectiveLine.Cohomology
