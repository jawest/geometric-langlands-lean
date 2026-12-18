import GLCProjectiveAFrameReduction
import GLCProjectiveAFrameFiber

/-! Every lift used by ReducedFrames has the specified reduction as an equality of sheaf morphisms, via the affine mapping property. -/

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
local notation "A" => DualNumber k[X]
local notation "T" => Spec (CommRingCat.of A)
local notation "R" => Spec (CommRingCat.of k[X])
local notation "ι₀" => fiber k
variable {M : (Spec (CommRingCat.of (DualNumber k[X]))).Modules}
  (r : (pull (fiber k)).obj M ≅ 𝒪 (Spec (CommRingCat.of k[X])))

open GLCAffineTildeLocalQuotient GLCAffineTildeHomUnique
variable (L : LocallyLine M)
local notation "P" => ModuleCat.of A A

theorem restrict_coordinate (e : Global M ≃ₗ[A] P)
    (he : ∀ x : Global M, GLCAffineCartier.Forms.poly ⊤ (e x).fst = value r ⊤ x) :
    (pull ι₀).map ((presentation r L).inv ≫ (GLCAffineTildeFunctor.sheafIso e).hom ≫
      (GLCAffineTildeUnit.sheafIso («R» := A)).hom) ≫ (pullUnitIso ι₀).hom = r.hom := by
  apply ((schemeAdj ι₀).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, show (schemeAdj ι₀).homEquiv _ _
    (pullUnitIso ι₀).hom = toPushUnit ι₀ from pullUnitIso_transpose ι₀]
  apply (cancel_epi (presentation r L).hom).mp
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  apply hom_ext_of_numerator
  intro x
  have h : (GLCAffineTildeFunctor.sheafIso e).hom.val.app (op ⊤) (numerator (Global M) ⊤ x) =
      numerator P ⊤ (e x) :=
    GLCAffineTildeFunctor.sheafIso_const e ⊤ x 1 (fun _ _ => Submonoid.one_mem _)
  change (toPushUnit ι₀).val.app (op ⊤) (KUniversal.extract ⊤
    ((GLCAffineTildeFunctor.sheafIso e).hom.val.app (op ⊤) (numerator (Global M) ⊤ x))) =
      value r ⊤ ((presentation r L).hom.val.app (op ⊤) (numerator (Global M) ⊤ x))
  rw [evaluation, h, KUniversal.extract_num, toPushUnit_app]
  exact (drop_poly _ _).trans (he x)

variable {S : (Effective.space k).Modules} {i : Side.{u}}

def chartData (i : Side.{u})
    (h : LocallyLine ((pull (Effective.chart k i)).obj S))
    (t : (pull ι₀).obj ((pull (Effective.chart k i)).obj S) ≅ 𝒪 R) :
    Effective.ProjectiveChart k S i :=
  ⟨_,projective t h,(presentation t h).symm,quotient t h⟩

theorem lifted_reduces (h : LocallyLine ((pull (Effective.chart k i)).obj S))
    (t : (pull ι₀).obj ((pull (Effective.chart k i)).obj S) ≅ 𝒪 R)
    (m : Lift (chartData i h t).red) :
    (pull ι₀).map ((Effective.liftedChartFrame (chartData i h t) m).hom ≫
      (GLCAffineTildeUnit.sheafIso («R» := A)).hom) ≫ (pullUnitIso ι₀).hom = t.hom := by
  change (pull ι₀).map (((presentation t h).inv ≫
    (GLCAffineTildeFunctor.sheafIso (Effective.liftedCoordinate (chartData i h t) m)).hom) ≫
    (GLCAffineTildeUnit.sheafIso («R» := A)).hom) ≫ _ = _
  rw [Category.assoc]
  exact restrict_coordinate t h _ (lift_value t h m)

end
end GLC1.ProjectiveLine.AFrame
