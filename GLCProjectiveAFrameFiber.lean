import GLCProjectiveAFrameLocal
import GLCProjectiveAFrameRing
import GLCProjectiveCartierGlobalPower

/-! Glue the genuine special-fibre inclusion from the two quotient maps. Restrict a single reduced trivialization to the two affine charts. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.AFrame
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)

open CategoryTheory.Limits
section Local
variable {X Y : Scheme.{u}} {M : X.Modules}

theorem locally_pull (h : LocallyLine M) (g : Y ⟶ X) : LocallyLine ((pull g).obj M) := by
  intro y
  obtain ⟨U,hU,⟨e⟩⟩ := h (g.base y)
  let V := g ⁻¹ᵁ U
  let p := g.resLE U V le_rfl
  have hp : p ≫ U.ι = V.ι ≫ g := by unfold p; rw [Scheme.Hom.resLE_comp_ι]
  exact ⟨V,hU,⟨(pullCompIso V.ι g).app M ≪≫ Charts.onOverlap U.ι p _ hp e ≪≫ pullUnitIso p⟩⟩
end Local

variable (k)
local notation "j" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing k i)))
local notation "l" i => chartMap k i
local notation "t" i => Effective.chart k i
local notation "q" => fiber k
local notation "u₀" => Spec.map (CommRingCat.ofHom (Thickening.π (thick (LaurentPolynomial k))))

theorem commute (i : Side.{u}) : (j i) ≫ q = u₀ ≫ Effective.opening k i := by
  unfold fiber Effective.opening
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))

theorem agree :
    pullback.fst (l Side.zero) (l Side.infinity) ≫ q ≫ (t Side.zero) =
      pullback.snd _ _ ≫ q ≫ (t Side.infinity) := by
  rw [← cancel_epi (Cartier.Global.laurentSquare k).isoPullback.hom,
    IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc,
    ← Category.assoc, commute, ← Category.assoc (j Side.infinity), commute,
    Category.assoc, Category.assoc]
  exact congrArg (fun z => (u₀) ≫ z) (Effective.square k).w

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

def inclusion : model k ⟶ Effective.space k :=
  (cover k).glueMorphisms (fun i => q ≫ (t i)) (compatible k)

theorem inclusion_chart (i : Side.{u}) : (l i) ≫ inclusion k = q ≫ (t i) :=
  (cover k).ι_glueMorphisms (fun i => q ≫ (t i)) (compatible k) i

variable {k} {S : (Effective.space k).Modules}
  (τ : (pull (inclusion k)).obj S ≅ 𝒪 (model k))

def reduced (i : Side.{u}) :
    (pull (fiber k)).obj ((pull (Effective.chart k i)).obj S) ≅
      𝒪 (Spec (CommRingCat.of k[X])) :=
  (pullCompIso (fiber k) (Effective.chart k i)).app S ≪≫
    Charts.onOverlap (inclusion k) (chartMap k i) _ (inclusion_chart k i) τ ≪≫
    pullUnitIso (chartMap k i)

end
end GLC1.ProjectiveLine.AFrame
