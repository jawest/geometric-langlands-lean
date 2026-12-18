import GLCProjectiveInferRealize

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
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)

/-! The two origins on the ordinary and thickened models, and their common reduction. -/
local notation "K" => DualNumber k
local notation "A" => DualNumber k[X]
local notation "Z" => space k
local notation:max "B" R:max => Spec (CommRingCat.of R)
variable (k)

def point : B k ⟶ model k :=
  Spec.map (CommRingCat.ofHom (evalRingHom (0 : k))) ≫ chartMap k Side.zero

def origin : B K ⟶ Z :=
  Spec.map (CommRingCat.ofHom (dual (evalRingHom (0 : k)))) ≫ chart k Side.zero

def drop : B k ⟶ B K := Spec.map (CommRingCat.ofHom (thick k).π)

theorem square : point k ≫ AFrame.inclusion k = drop k ≫ origin k := by
  unfold point drop origin
  rw [Category.assoc, AFrame.inclusion_chart, ← Category.assoc, ← Category.assoc,
    AFrame.fiber, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map f ≫ chart k Side.zero)
    (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))

def chartBase : B A ⟶ B K := Spec.map (CommRingCat.ofHom (dual (C : k →+* k[X])))

theorem base_match :
    opening k Side.zero ≫ chartBase k = opening k Side.infinity ≫ chartBase k := by
  unfold opening chartBase
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  have same (c : k) : (C c).toLaurent = LaurentPolynomial.invert (C c).toLaurent := by
    rw [toLaurent_C, LaurentPolynomial.invert_C]
  exact TrivSqZeroExt.ext (same (show K from z).fst) (same (show K from z).snd)

theorem base_compatible (i j : Side.{u}) :
    pullback.fst (chart k i) (chart k j) ≫ chartBase k =
      pullback.snd _ _ ≫ chartBase k := by
  have e : pullback.fst (chart k Side.zero) (chart k Side.infinity) ≫ chartBase k =
      pullback.snd _ _ ≫ chartBase k := by
    rw [← cancel_epi (Effective.square k).isoPullback.hom,
      IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
    exact base_match k
  by_cases h : i = j
  · subst j
    rw [show pullback.fst (chart k i) (chart k i) = pullback.snd _ _ from
      (cancel_mono _).mp pullback.condition]
  cases i <;> cases j
  · exact (h rfl).elim
  · exact e
  · rw [← cancel_epi (pullbackSymmetry (chart k Side.zero) (chart k Side.infinity)).hom,
      pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc]
    exact e.symm
  · exact (h rfl).elim

def structureMap : Z ⟶ B K :=
  (Effective.glue k).openCover.glueMorphisms (fun _ => chartBase k) (base_compatible k)

theorem chart_base (i : Side.{u}) : chart k i ≫ structureMap k = chartBase k :=
  (Effective.glue k).openCover.ι_glueMorphisms (fun _ => chartBase k) (base_compatible k) i

theorem section_base : origin k ≫ structureMap k = 𝟙 _ := by
  unfold origin
  rw [Category.assoc, chart_base, chartBase, ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  exact TrivSqZeroExt.ext (show eval 0 (C (show K from z).fst) = _ from eval_C)
    (show eval 0 (C (show K from z).snd) = _ from eval_C)

end
end GLC1.ProjectiveLine.RigidLine
