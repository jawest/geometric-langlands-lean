import GLCProjectiveAFrameUnit
import GLCProjectiveKUnivScalar
import GLCAffineCartierNumerators

/-! Recover the affine presentation on the actual global-section module. Its map back to the line is the canonical evaluation morphism. -/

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

theorem poly_bij (B : Type u) [CommRing B] :
    Function.Bijective (StructureSheaf.toOpen B ⊤) :=
  ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).inv

def basis : A ≃ₗ[A] Global M :=
  let x : Global M := (lifted r L).choose
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton A _ x) (by
    have h := ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation.{u} (T).ringCatSheaf (op ⊤)).mapIso (frame r L)).hom
    have e : (fun a : A => (frame r L).hom.val.app (op ⊤) (KUniversal.poly k ⊤ a)) =
        (fun a : A => a • x) := by
      funext a
      change (fromUnit (lifted r L).choose).val.app (op ⊤) _ = _
      rw [fromUnit_app, show rest (show (⊤ : (T).Opens) ≤ ⊤ from le_top) (lifted r L).choose =
        (lifted r L).choose from (sectionsTop M).apply_symm_apply _]
      rfl
    exact (congrArg Function.Bijective e).mp (h.comp (poly_bij A)))

include r L in
theorem projective : Module.Projective A (Global M) :=
  Module.Projective.of_equiv (basis r L)

theorem basis_value (a : A) :
    value r ⊤ (basis r L a) = GLCAffineCartier.Forms.poly ⊤ a.fst := by
  change value r ⊤ (KUniversal.poly k ⊤ a • (lifted r L).choose) = _
  rw [value_smul, (lifted r L).choose_spec, mul_one, drop_poly]
  rfl

local notation "P" => ModuleCat.of A A

def presentation : tilde (Global M) ≅ M :=
  GLCAffineTildeFunctor.sheafIso (M := Global M) (N := P) (basis r L).symm ≪≫
    GLCAffineTildeUnit.sheafIso ≪≫ frame r L

theorem evaluation (x : Global M) :
    (presentation r L).hom.val.app (op ⊤) (numerator (Global M) ⊤ x) = x := by
  let a := (basis r L).symm x
  have h : (GLCAffineTildeFunctor.sheafIso (M := Global M) (N := P) (basis r L).symm).hom.val.app
      (op ⊤) (numerator (Global M) ⊤ x) = numerator P ⊤ a :=
    GLCAffineTildeFunctor.sheafIso_const (M := Global M) (N := P) (basis r L).symm ⊤ x 1
      (fun _ _ => Submonoid.one_mem _)
  change (fromUnit (lifted r L).choose).val.app (op ⊤) (KUniversal.extract ⊤
    ((GLCAffineTildeFunctor.sheafIso (M := Global M) (N := P) (basis r L).symm).hom.val.app
      (op ⊤) (numerator (Global M) ⊤ x))) = _
  rw [h, KUniversal.extract_num, fromUnit_app, show rest (show (⊤ : (T).Opens) ≤ ⊤ from le_top)
    (lifted r L).choose = (lifted r L).choose from (sectionsTop M).apply_symm_apply _]
  exact (basis r L).apply_symm_apply x

theorem canonical : (presentation r L).hom =
    GLCAffineTildeFromGlobal.fromGlobal (G := M) (𝟙 (Global M)) := by
  apply hom_ext_of_numerator
  intro x
  rw [evaluation, GLCAffineTildeFromGlobal.fromGlobal_numerator]
  rfl

end
end GLC1.ProjectiveLine.AFrame
