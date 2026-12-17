import GLCProjectiveCartierFreeTransition
import GLCAffineCartierPatchIso
import GLCAffineCartierUniversalLine

/-! Recover the matching sheaf directly from the ordinary pushforward of 𝒪.
The comparison is the actual restriction of functions on both charts. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback
namespace GLC1.ProjectiveLine.Cartier.PowerSum
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 380000
open TwoChart Direct PowerCover
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ) [NeZero p]
local notation "L₀" => LaurentPolynomial k
open GLCSchemeModuleComposition

private theorem adj_bijective {S B : Scheme.{u}} (l : S ⟶ B) [IsOpenImmersion l]
    {M : B.Modules} {N : S.Modules} (f : M ⟶ (push l).obj N)
    (t : (pull l).obj M ≅ N) (he : t.hom = ((schemeAdj l).homEquiv _ _).symm f)
    (V : B.Opens) (hv : V ≤ l.opensRange) : Function.Bijective (f.val.app (op V)) := by
  have h : (schemeAdj l).homEquiv M N t.hom = f := by rw [he, Equiv.apply_symm_apply]
  rw [← h]
  have hb := ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation.{u} S.ringCatSheaf (op (l ⁻¹ᵁ V))).mapIso t).hom
  exact hb.comp (GLCAffineCartier.Geometry.unit_bijective l M V hv)

private theorem bring_bijective {S B C : Scheme.{u}} {M : B.Modules} {N : S.Modules}
    (l : B ⟶ C) (r : S ⟶ B) [IsOpenImmersion r] (t : S ⟶ C) (h : r ≫ l = t)
    (f : M ⟶ (push r).obj N) (e : (pull r).obj M ≅ N)
    (he : e.hom = ((schemeAdj r).homEquiv _ _).symm f)
    (V : C.Opens) (hv : l ⁻¹ᵁ V ≤ r.opensRange) :
    Function.Bijective ((bring l r t h f).val.app (op V)) := by
  subst t
  exact adj_bijective r f e he _ hv

private theorem fst_bijective {C : Scheme.{u}} {L B R E : C.Modules}
    {x : L ⟶ B} {y : L ⟶ R} {f : B ⟶ E} {g : R ⟶ E}
    (h : IsPullback x y f g) (V : C.Opens) (hg : Function.Bijective (g.val.app (op V))) :
    Function.Bijective (x.val.app (op V)) :=
  Charts.first_bijective (Equalizer.lift_on_open f g h V)
    (fun u => congrArg (fun t : L ⟶ E => t.val.app (op V) u) h.w) hg

local notation "W" => Spec (CommRingCat.of L₀)
local notation "A" => Spec (CommRingCat.of k[X])
local notation "Z" => model k
local notation "ι" i => chartMap k i
local notation "j" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing k i)))
local notation "l₀" => (j Side.zero) ≫ ι Side.zero
local notation "𝒪₁" B => SheafOfModules.unit (Scheme.ringCatSheaf B)
local notation "U" => upstairs k p 1
attribute [local instance] laurent_open

abbrev directImage := (push (Global.power k p)).obj (𝒪₁ Z)

private theorem boundary_bijective (s : Side.{u}) (V : (Z).Opens)
    (hv : (ι s) ⁻¹ᵁ V ≤ Overlap.punctured k) :
    Function.Bijective (((U).boundary s).val.app (op V)) := by
  have e := bring_bijective (ι s) (j s) (l₀) (Global.common_chart k s)
    (edge (Global.chart_stretch k p s)) (PowerCover.overlapIso k p s) rfl V
    (hv.trans (laurent_range k s).ge)
  rw [function_edge] at e
  exact e

private theorem proj_bijective (s : Side.{u}) (V : (Z).Opens) (hv : V ≤ (ι s).opensRange) :
    Function.Bijective (((U).proj s).val.app (op V)) := by
  have h : IsPullback ((U).proj Side.zero) ((U).proj Side.infinity)
      ((U).boundary Side.zero) ((U).boundary Side.infinity) := IsPullback.of_hasPullback _ _
  cases s
  · exact fst_bijective h V (boundary_bijective k p Side.infinity V
      (((ι Side.infinity).preimage_le_preimage_of_le hv).trans (infinity_inter k).le))
  · exact fst_bijective h.flip V (boundary_bijective k p Side.zero V
      (((ι Side.zero).preimage_le_preimage_of_le hv).trans (zero_inter k).le))

omit [NeZero p] in
private theorem route (s : Side.{u}) :
    edge (Global.chart_power k p s) ≫ (U).boundary s = edge (Global.common_power k p) := by
  have e := overlap_route k p s
  rw [function_edge] at e
  exact e

def toModes : directImage k p ⟶ (U).glued :=
  pullback.lift (edge (Global.chart_power k p Side.zero)) (edge (Global.chart_power k p Side.infinity))
    ((route k p Side.zero).trans (route k p Side.infinity).symm)

omit [NeZero p] in
theorem toModes_chart (s : Side.{u}) :
    toModes k p ≫ (U).proj s = edge (Global.chart_power k p s) := by
  cases s
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

def pushIso : directImage k p ≅ (U).glued := by
  haveI : IsIso (toModes k p) := by
    apply GLCAffineCartier.Signed.patch_iso (GLCAffineCartier.Forms.atlas k)
    rintro V ⟨s, hs⟩
    apply GLCAffineCartier.Signed.bijective_of_projection _ _ _ (proj_bijective k p s V hs)
    rw [toModes_chart]
    exact adj_bijective _ _ (PowerCover.chartIso k p s) rfl V hs
  exact asIso (toModes k p)

end
end GLC1.ProjectiveLine.Cartier.PowerSum
