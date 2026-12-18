import GLCProjectiveAFrameGlobal

/-! Start from the actual structure module with the negative reduced coordinate. Every choice of lifted basis reads X + ε as −X modulo ε. -/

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

open GLCAffineTildeLocalQuotient

theorem structure_line (Y : Scheme.{u}) : LocallyLine (𝒪 Y) :=
  fun _ => ⟨⊤,trivial,⟨pullUnitIso _⟩⟩

variable (k)
local notation "A" => DualNumber k[X]
local notation "T" => Spec (CommRingCat.of A)
local notation "R" => Spec (CommRingCat.of k[X])
local notation "ι₀" => fiber k

def negative : (pull ι₀).obj (𝒪 T) ≅ 𝒪 R := pullUnitIso ι₀ ≪≫ (-(Iso.refl _))

def testSection : Global (𝒪 T) := KUniversal.poly k ⊤ (X,1)

theorem negative_value : value (negative k) ⊤ (testSection k) =
    GLCAffineCartier.Forms.poly ⊤ (-X : k[X]) := by
  have h : leg ι₀ (negative k) = toPushUnit ι₀ ≫ (push ι₀).map (-(𝟙 (𝒪 R))) := by
    unfold leg negative
    rw [Iso.trans_hom, Adjunction.homEquiv_naturality_right, show (schemeAdj ι₀).homEquiv _ _
      (pullUnitIso ι₀).hom = toPushUnit ι₀ from pullUnitIso_transpose ι₀]
    rfl
  unfold value
  rw [h, map_neg]
  change -((toPushUnit ι₀).val.app (op ⊤) (KUniversal.poly k ⊤ (X,1))) = _
  rw [toPushUnit_app]
  exact congrArg Neg.neg (drop_poly (k := k) ⊤ (X,1))

def testReduction := quotient (negative k) (structure_line T)

theorem signed_test (m : Lift (testReduction k)) :
    letI := projective (negative k) (structure_line T)
    ((trivialize (testReduction k) m).symm (testSection k)).fst = -X := by
  letI := projective (negative k) (structure_line T)
  apply (poly_bij k[X]).1
  exact (lift_value (negative k) (structure_line T) m (testSection k)).trans (negative_value k)

theorem rational :
    (testReduction ℚ).read (testSection ℚ) = -X ∧
    (testReduction ℚ).read (testSection ℚ) ≠ 0 := by
  have h : (testReduction ℚ).read (testSection ℚ) = -X :=
    (poly_bij ℚ[X]).1 ((quotient_value (negative ℚ) (structure_line _) _).trans (negative_value ℚ))
  exact ⟨h, h.symm ▸ neg_ne_zero.mpr X_ne_zero⟩

end
end GLC1.ProjectiveLine.AFrame
