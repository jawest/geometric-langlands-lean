import GLCProjectiveCartierDirectCones
import GLCAffineCartierFrames

/-! The power-map direct images for the two signed polynomial frames
and for the Laurent dX/X frame. All coefficient maps fix the field. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCAffineTildeHomUnique GLCAffineTildeLocalQuotient GLCSchemeModulePullback
open GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cartier.Direct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open TwoChart Forms Polynomial KaehlerDifferential
open LaurentPolynomial (T)

variable (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p]
local notation "L₀" => LaurentPolynomial k
local notation "P" => AlgHom.toRingHom (expand k p)
local notation "Q" => AlgHom.toRingHom (stretch k p)
attribute [local instance] laurent_principal

def chartIso := directIso P
def overlapIso := directIso Q

def chartD (i : Side.{u}) : target P ⟶ target P :=
  directMap P (over (expand k p) (affineD k i) (affineD_mul k i p))

def overlapD : target Q ⟶ target Q :=
  directMap Q (over (stretch k p) (euler k) (euler_mul k p))

def chartOperator (i : Side.{u}) : Operator k[X] p k[X] where
  op := (affineD k i).toAddMonoidHom
  power r x := by
    change frame k i (D k k[X] (r ^ p * x)) = r ^ p • frame k i (D k k[X] x)
    rw [Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul k,
      CharP.cast_eq_zero k p, zero_smul, smul_zero, add_zero, map_smul]

def overlapOperator : Operator L₀ p L₀ where
  op := (euler k).toAddMonoidHom
  power r x := by
    change laurentFrame k (D k L₀ (r ^ p * x)) * T 1 = r ^ p * (laurentFrame k (D k L₀ x) * T 1)
    rw [Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul k,
      CharP.cast_eq_zero k p, zero_smul, smul_zero, add_zero, map_smul, smul_eq_mul, mul_assoc]

theorem chartD_apply (i : Side.{u}) (U : (Spec (CommRingCat.of k[X])).Opens)
    (x : Sec (target P) U) :
    (chartD k p i).val.app (op U) x =
      derive (chartOperator k p i) (Spec.map (CommRingCat.ofHom P) ⁻¹ᵁ U) x :=
  directMap_apply P (chartOperator k p i) (over (expand k p) (affineD k i)
    (affineD_mul k i p)) (fun _ => rfl) U x

theorem overlapD_apply (U : (Spec (CommRingCat.of L₀)).Opens) (x : Sec (target Q) U) :
    (overlapD k p).val.app (op U) x =
      derive (overlapOperator k p) (Spec.map (CommRingCat.ofHom Q) ⁻¹ᵁ U) x :=
  directMap_apply Q (overlapOperator k p) (over (stretch k p) (euler k)
    (euler_mul k p)) (fun _ => rfl) U x

def chartKernel (i : Side.{u}) := kernel P (affinePush k i p)
def chartCokernel (i : Side.{u}) := cokernel P (affinePush k i p)
def overlapKernel := kernel Q (laurentPush k p)
def overlapCokernel := cokernel Q (laurentPush k p)

end
end GLC1.ProjectiveLine.Cartier.Direct
