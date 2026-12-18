import GLCProjectiveCFrameRing
import GLCProjectiveWeightBase

/-! Glue the quotient maps on both charts, then restrict a single chosen trivialization of the reduced line. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.CFrame
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
open AFrame (LocallyLine leg leg_bijective leg_onto locally_pull)
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)
local notation "A" => (Base k)[X]
local notation "B" => LaurentPolynomial (Base k)
local notation "T" => Spec (CommRingCat.of A)
local notation "R" => Spec (CommRingCat.of k[X])

open CategoryTheory.Limits
variable (k)
local notation "j" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing k i)))
local notation "l" i => chartMap k i
local notation "t" i => chart (Base k) i
local notation "q" => fiber k
local notation "u₀" => Spec.map (CommRingCat.ofHom (Weight.laurent (Cubic.reduce k)))

theorem commute (i : Side.{u}) : (j i) ≫ q = u₀ ≫ opening (Base k) i := by
  unfold fiber opening
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  cases i
  · exact (Weight.change_chart (Cubic.reduce k) p).symm
  · change LaurentPolynomial.invert (p.map (Cubic.reduce k)).toLaurent =
      Weight.laurent (Cubic.reduce k) (LaurentPolynomial.invert p.toLaurent)
    rw [Weight.change_invert,Weight.change_chart]

theorem agree :
    pullback.fst (l Side.zero) (l Side.infinity) ≫ q ≫ (t Side.zero) =
      pullback.snd _ _ ≫ q ≫ (t Side.infinity) := by
  rw [← cancel_epi (Cartier.Global.laurentSquare k).isoPullback.hom,
    IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc,
    ← Category.assoc, commute, ← Category.assoc (j Side.infinity), commute,
    Category.assoc, Category.assoc]
  exact congrArg (fun z => (u₀) ≫ z) (Cubic.square (Base k)).w

theorem compatible (i i' : Side.{u}) :
    pullback.fst (l i) (l i') ≫ q ≫ (t i) =
      pullback.snd _ _ ≫ q ≫ (t i') := by
  by_cases h : i = i'
  · subst i'
    rw [show pullback.fst (l i) (l i) = pullback.snd _ _ from (cancel_mono _).mp pullback.condition]
  cases i <;> cases i'
  · exact (h rfl).elim
  · exact agree k
  · rw [← cancel_epi (pullbackSymmetry (l Side.zero) (l Side.infinity)).hom,
      pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc]
    exact (agree k).symm
  · exact (h rfl).elim

def inclusion : model k ⟶ space (Base k) :=
  (cover k).glueMorphisms (fun i => q ≫ (t i)) (compatible k)

theorem inclusion_chart (i : Side.{u}) : (l i) ≫ inclusion k = q ≫ (t i) :=
  (cover k).ι_glueMorphisms (fun i => q ≫ (t i)) (compatible k) i

variable {k} {S : (space (Base k)).Modules}
  (τ : (pull (inclusion k)).obj S ≅ 𝒪 (model k))

def reduced (i : Side.{u}) :
    (pull (fiber k)).obj ((pull (chart (Base k) i)).obj S) ≅
      𝒪 (Spec (CommRingCat.of k[X])) :=
  (pullCompIso (fiber k) (chart (Base k) i)).app S ≪≫
    Charts.onOverlap (inclusion k) (chartMap k i) _ (inclusion_chart k i) τ ≪≫
    pullUnitIso (chartMap k i)

end
end GLC1.ProjectiveLine.CFrame
