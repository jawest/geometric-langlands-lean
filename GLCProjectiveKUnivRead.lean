import GLCProjectiveKUnivUnit
import GLCProjectiveKUnivRelative
import GLCProjectiveKUnivScalar

/-! Apply the zero-potential connection to the ring section times the actual unit frame. Its two reads are the corresponding scalar derivatives. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.KUniversal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective
variable (k : Type u) [Field k]
local notation "K" => DualNumber k
local notation "A" => DualNumber k[X]
local notation "B" => DualNumber (LaurentPolynomial k)
local notation "V" => Spec (CommRingCat.of A)
local notation "Z" => space k
local notation "M₀" => ModuleCat.of A A
local notation "M₁" => ModuleCat.of B B
local notation "j" i => Spec.map (CommRingCat.ofHom (Effective.res k i))
local notation "ι" i => chart k i

local notation "r" => Effective.boundary k (lineUnit (base k))
local notation "s" => Effective.boundary k (formUnit (base k))
local notation "L₀" => sectionsLine (base k)
local notation "F₀" => sectionsForms (base k)

def differentiate (U : (Z).Opens) : Γ(Z,U) →+ Sec F₀ U :=
  (operation r s (pieces (base k)) (middle (base k)) (horizontal (base k)) U).comp
    (LinearMap.toSpanSingleton Γ(Z,U) (Sec L₀ U) (unitSection k U)).toAddMonoidHom

theorem unit_res {U W : (Z).Opens} (f : W ⟶ U) :
    (L₀).val.map f.op (unitSection k U) = unitSection k W :=
  GLCAffineCartier.Forms.Patches.twice (N := L₀) (homOfLE (show U ≤ ⊤ from le_top)) f (top_pair k).choose

theorem diff_res {U W : (Z).Opens} (f : W ⟶ U) (a : Γ(Z,U)) :
    differentiate k W ((Z).presheaf.map f.op a) =
      (F₀).val.map f.op (differentiate k U a) := by
  refine Eq.trans ?_ (operation_res r s (pieces (base k)) (middle (base k))
    (horizontal (base k)) f (a • unitSection k U))
  have h := (L₀).val.map_smul f.op a (unitSection k U)
  rw [unit_res] at h
  exact congrArg (operation r s (pieces (base k)) (middle (base k)) (horizontal (base k)) W) h.symm

def read (i : Side.{u}) (U : (Z).Opens) (a : Sec F₀ U) : Γ(V, chart k i ⁻¹ᵁ U) :=
  extract (chart k i ⁻¹ᵁ U) ((pr s i).val.app (op U) a)

theorem read_add (i : Side.{u}) (U : (Z).Opens) (a b : Sec F₀ U) :
    read k i U (a+b) = read k i U a + read k i U b := by
  unfold read
  rw [map_add, map_add]

theorem read_smul (i : Side.{u}) (U : (Z).Opens) (a : Γ(Z,U)) (x : Sec F₀ U) :
    read k i U (a • x) = (ι i).app U a * read k i U x := by
  unfold read
  have h : (pr s i).val.app (op U) (a • x) =
      (ι i).app U a • (show Sec (tilde M₀) (chart k i ⁻¹ᵁ U) from (pr s i).val.app (op U) x) :=
    ((pr s i).val.app (op U)).hom.map_smul a x
  rw [h, map_smul, smul_eq_mul]

theorem read_d (i : Side.{u}) (U : (Z).Opens) (a : Γ(Z,U)) :
    read k i U (differentiate k U a) =
      scalarD (relative (RegularDR.chartDer k i)) (chart k i ⁻¹ᵁ U) ((ι i).app U a) := by
  have h : (pr r i).val.app (op U) (a • unitSection k U) =
      (ι i).app U a • (show Sec (tilde M₀) (chart k i ⁻¹ᵁ U) from
        (pr r i).val.app (op U) (unitSection k U)) :=
    ((pr r i).val.app (op U)).hom.map_smul a _
  rw [unit_read] at h
  unfold read
  change extract _ ((pr s i).val.app (op U)
    (operation r s (pieces (base k)) (middle (base k)) (horizontal (base k)) U (a • unitSection k U))) = _
  rw [operation_chart, h]
  change extract _ ((localOp (relative (RegularDR.chartDer k i)) (coeff (base k) i)).app (chart k i ⁻¹ᵁ U) _) = _
  rw [coeff_zero, extract_op]

theorem read_bijective (i : Side.{u}) (U : (Z).Opens) (hu : U ≤ (ι i).opensRange) :
    Function.Bijective (read k i U) :=
  (extract (chart k i ⁻¹ᵁ U)).bijective.comp
    (Effective.bij (chart k) (opening k) (common k) (route k) (Effective.square k)
      (toCommon k (formUnit (base k))) i U hu)

end
end GLC1.ProjectiveLine.KUniversal
