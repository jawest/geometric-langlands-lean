import GLCProjectiveCartierFreeCover

/-! Restrict the ordinary direct image of the structure sheaf to each
invariant target open and exhibit the associated free modules. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback
namespace GLC1.ProjectiveLine.Cartier.PowerCover
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart Direct
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ) [NeZero p]
local notation "L₀" => LaurentPolynomial k
local notation "P" => AlgHom.toRingHom (expand k p)
local notation "Q" => AlgHom.toRingHom (stretch k p)
local notation "W" => Spec (CommRingCat.of L₀)
local notation "A" => Spec (CommRingCat.of k[X])
local notation "Z" => model k
local notation "ι" i => chartMap k i
local notation "j" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing k i)))
local notation "a₀" => Spec.map (CommRingCat.ofHom P)
local notation "b₀" => Spec.map (CommRingCat.ofHom Q)
open GLCSchemeModuleComposition
local notation "𝒪₁" B => SheafOfModules.unit (Scheme.ringCatSheaf B)

section
variable {S B : Scheme.{u}} {l : S ⟶ B} {a : S ⟶ S} {F : B ⟶ B}
    (e : l ≫ F = a ≫ l)

/-- Restriction upstairs, with the equality of the two composites made explicit. -/
def edge : (push F).obj (𝒪₁ B) ⟶ (push l).obj ((push a).obj (𝒪₁ S)) :=
  (push F).map (toPushUnit l) ≫ (Global.swap e (𝒪₁ S)).hom

theorem edge_top (x : Γ(B, ⊤)) :
    (edge e).val.app (op ⊤) x = l.app ⊤ x := by
  change (Global.swap e (𝒪₁ S)).hom.val.app (op ⊤) ((toPushUnit l).val.app (op ⊤) x) = _
  rw [Global.swap_top, toPushUnit_app]

variable [IsOpenImmersion l] (h : F ⁻¹ᵁ l.opensRange = l.opensRange)
include h in
private theorem bijective (U : B.Opens) (hu : U ≤ l.opensRange) :
    Function.Bijective ((edge e).val.app (op U)) := by
  let V := F ⁻¹ᵁ U
  letI := l.isIso_app V ((F.preimage_le_preimage_of_le hu).trans h.le)
  have hb : Function.Bijective ((toPushUnit l).val.app (op V)) := by
    change Function.Bijective (fun x : Γ(B, V) =>
      ((toPushUnit l).val.app (op V) x : Γ(S, l ⁻¹ᵁ V)))
    simp only [toPushUnit_app]
    exact ConcreteCategory.bijective_of_isIso (l.app V)
  have hs := ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation.{u} B.ringCatSheaf (op U)).mapIso (Global.swap e (𝒪₁ S))).hom
  exact hs.comp hb

def onOpen (h : F ⁻¹ᵁ l.opensRange = l.opensRange) :
    (pull l).obj ((push F).obj (𝒪₁ B)) ≅ (push a).obj (𝒪₁ S) :=
  haveI := GLCOpenModuleCriterion.isIso_adjoint l (edge e) (bijective e h)
  asIso (((schemeAdj l).homEquiv _ _).symm (edge e))

end

attribute [local instance] laurent_open laurent_principal

def chartIso (i : Side.{u}) :
    (pull (ι i)).obj ((push (Global.power k p)).obj (𝒪₁ Z)) ≅ target P :=
  onOpen (Global.chart_power k p i) (chart_preimage k p i)

def overlapIso (i : Side.{u}) :
    (pull (j i)).obj (target P) ≅ target Q :=
  onOpen (Global.chart_stretch k p i) (by rw [laurent_range, punctured_preimage])

def chartFree (i : Side.{u}) :
    (pull (ι i)).obj ((push (Global.power k p)).obj (𝒪₁ Z)) ≅
      (ModuleCat.of k[X] (Fin p → k[X])).tilde :=
  chartIso k p i ≪≫ (directIso P).symm ≪≫
    GLCAffineTildeFunctor.sheafIso (M := restricted P)
      (N := ModuleCat.of k[X] (Fin p → k[X])) (chartBasis k p).equivFun

def overlapFree (i : Side.{u}) :
    (pull (j i)).obj ((pull (ι i)).obj ((push (Global.power k p)).obj (𝒪₁ Z))) ≅
      (ModuleCat.of L₀ (Fin p → L₀)).tilde :=
  (pull (j i)).mapIso (chartIso k p i) ≪≫ overlapIso k p i ≪≫ (directIso Q).symm ≪≫
    GLCAffineTildeFunctor.sheafIso (M := restricted Q)
      (N := ModuleCat.of L₀ (Fin p → L₀)) (laurentBasis k p).equivFun

end
end GLC1.ProjectiveLine.Cartier.PowerCover
