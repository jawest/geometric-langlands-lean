import GLCProjectiveCartierGlobalGlue
import GLCProjectiveCartierGlobalSections

/-! Compare the pushforward of the additive differential to the
linear differential of the split Cartier model on every target open. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cartier.Global
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open TwoChart Direct Polynomial

private theorem move_op {S T : Scheme.{u}} {f g : S ⟶ T} (e : f = g)
    {M : S.Modules} (D : SectionOp M) (U : T.Opens) (x : Sec M (f ⁻¹ᵁ U)) :
    (move e M).hom.val.app (op U) (D.app (f ⁻¹ᵁ U) x) =
      D.app (g ⁻¹ᵁ U) ((move e M).hom.val.app (op U) x) := by
  subst g
  rfl

private theorem app_injective {S : Scheme.{u}} {M N : S.Modules} (e : M ≅ N)
    (U : S.Opens) : Function.Injective (e.hom.val.app (op U)) := by
  have h : Function.LeftInverse (e.inv.val.app (op U)) (e.hom.val.app (op U)) :=
    fun x => congrArg (fun f : M ⟶ M => f.val.app (op U) x) e.hom_inv_id
  exact h.injective

variable (k : Type u) [Field k] (p : ℕ)
local notation "L₀" => LaurentPolynomial k
local notation "W" => Spec (CommRingCat.of L₀)
local notation "A" => Spec (CommRingCat.of k[X])
local notation "Z" => model k
local notation "ι" i => chartMap k i
local notation "j" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing k i)))
local notation "l₀" => (j Side.zero) ≫ ι Side.zero
local notation "a₀" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (expand k p)))
local notation "b₀" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (stretch k p)))
variable [CharP k p]
local notation "F" => power k p
local notation "e₀" => comparison k p 1
local notation "e₁" => comparison k p X
local notation "d" => Data.Arrow.globalMap (differential k p)
local notation "O₀" => downstairs k 1
local notation "Ω₁" => downstairs k X

/-- The linear map on the ordinary scheme direct images. -/
def pushD : term k p 1 ⟶ term k p X := (e₀).hom ≫ d ≫ (e₁).inv

theorem pushD_comparison : pushD k p ≫ (e₁).hom = (e₀).hom ≫ d := by
  rw [pushD, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem pushD_chart (i : Side.{u}) :
    pushD k p ≫ chartProjection k p X i =
      chartProjection k p 1 i ≫ (push (ι i)).map (chartD k p i) := by
  rw [← comparison_chart, ← Category.assoc, pushD_comparison, Category.assoc,
    Data.Arrow.proj_map, ← Category.assoc, comparison_chart, differential_chart]

variable [NeZero p]

private theorem chart_op (i : Side.{u}) (U : (Z).Opens)
    (x : Sec (ordinary k[X]).sheaf ((ι i) ⁻¹ᵁ ((F) ⁻¹ᵁ U))) :
    (chartIso k p X i).hom.val.app (op U)
        ((onChart k p i).app ((ι i) ⁻¹ᵁ ((F) ⁻¹ᵁ U)) x) =
      (chartD k p i).val.app (op ((ι i) ⁻¹ᵁ U)) ((chartIso k p 1 i).hom.val.app (op U) x) := by
  rw [chartD_apply]
  exact (congrArg ((GLCAffineTildeUnit.sheafIso (R := k[X])).hom.val.app
    (op (a₀ ⁻¹ᵁ ((ι i) ⁻¹ᵁ U)))) (move_op (chart_power k p i) (onChart k p i) U x)).trans
      (unit_action (chartOperator k p i) _ _)

private theorem derivative_proj (i : Side.{u}) (U : (Z).Opens)
    (x : Sec (O₀).glued ((F) ⁻¹ᵁ U)) :
    (chartProjection k p X i).val.app (op U) (derivative k p ((F) ⁻¹ᵁ U) x) =
      (chartD k p i).val.app (op ((ι i) ⁻¹ᵁ U)) ((chartProjection k p 1 i).val.app (op U) x) :=
  (congrArg ((chartIso k p X i).hom.val.app (op U))
    (derivative_chart k p ((F) ⁻¹ᵁ U) x i)).trans (chart_op k p i U _)

/-- The linear map is precisely the original additive differential on
the inverse image open. In particular this tests arbitrary local sections. -/
theorem pushD_app (U : (Z).Opens) (x : Sec (O₀).glued ((F) ⁻¹ᵁ U)) :
    (pushD k p).val.app (op U) x = derivative k p ((F) ⁻¹ᵁ U) x := by
  apply section_ext k (Ω₁) ((F) ⁻¹ᵁ U)
  intro i
  have h := (square_app (pushD_chart k p i) U x).trans (derivative_proj k p i U x).symm
  exact app_injective (chartIso k p X i) U h

end
end GLC1.ProjectiveLine.Cartier.Global
