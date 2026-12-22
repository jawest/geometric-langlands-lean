import GLCAmitsurFrontTensor
import GLCAmitsurFixedPropagation

/-! Relate the fixed-part front comparison to the relative extension
tensor, at the level of compatible stage actions. -/
open CategoryTheory
open scoped TensorProduct ChangeOfRings
namespace GLCAmitsurFrontCartesian
open GLCAmitsurCofaceAlgebra GLCAmitsurFixedPropagation GLCAmitsurFrontTensor
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (D : SemilinearFaces A B)

/-- Recover the ordinary stage module from its algebra action on the
underlying A-module. -/
def stageModule (n : ℕ) : Module (power A B (n+1)) (D.obj n) :=
  Module.compHom (D.obj n) (D.action n).toRingHom

theorem stageModule_tower (n : ℕ) :
    letI := stageModule D n
    IsScalarTower A (power A B (n+1)) (D.obj n) := by
  letI := stageModule D n
  refine ⟨fun a p x => ?_⟩
  change D.action n (a • p) x = a • D.action n p x
  rw [map_smul, LinearMap.smul_apply]

/-- The relative extension tensor for the leading insertion compares
to adjoining the B factor without altering the source module. -/
def frontEquiv (n : ℕ) :
    letI : Algebra (power A B (n+1)) (power A B (n+2)) := (insert A B (n+1) 0).toAlgebra
    letI := stageModule D n
    (power A B (n+2) ⊗[power A B (n+1)] D.obj n) ≃ₗ[A] B ⊗[A] D.obj n := by
  letI : Algebra (power A B (n+1)) (power A B (n+2)) := (insert A B (n+1) 0).toAlgebra
  letI := stageModule D n
  letI := stageModule_tower D n
  exact frontTensor A B (n+1) (D.obj n)

theorem frontEquiv_symm_tmul (n : ℕ) (b : B) (x : D.obj n) :
    letI : Algebra (power A B (n+1)) (power A B (n+2)) := (insert A B (n+1) 0).toAlgebra
    letI := stageModule D n
    (frontEquiv D n).symm (b ⊗ₜ[A] x) =
      (show power A B (n+2) from b ⊗ₜ[A] (1 : power A B (n+1))) ⊗ₜ[power A B (n+1)] x := by
  letI : Algebra (power A B (n+1)) (power A B (n+2)) := (insert A B (n+1) 0).toAlgebra
  letI := stageModule D n
  letI := stageModule_tower D n
  exact frontTensor_symm_tmul A B (n+1) (D.obj n) b x

/-- An actual relative adjoint with the expected reading on pure tensors
gives precisely the front map used in the fixed-part comparison. -/
theorem frontStep_eq (n : ℕ) :
    letI : Algebra (power A B (n+1)) (power A B (n+2)) := (insert A B (n+1) 0).toAlgebra
    letI := stageModule D n
    ∀ (g : (power A B (n+2) ⊗[power A B (n+1)] D.obj n) →ₗ[A] D.obj (n+1)),
    (∀ b x, g ((show power A B (n+2) from b ⊗ₜ[A] (1 : power A B (n+1))) ⊗ₜ[power A B (n+1)] x) =
      D.action (n+1) (b ⊗ₜ[A] (1 : power A B (n+1))) (D.face n 0 x)) →
    D.frontStep n = g.comp (frontEquiv D n).symm.toLinearMap := by
  letI : Algebra (power A B (n+1)) (power A B (n+2)) := (insert A B (n+1) 0).toAlgebra
  letI := stageModule D n
  intro g hg
  apply TensorProduct.ext'
  intro b x
  change D.frontStep n (b ⊗ₜ[A] x) = g ((frontEquiv D n).symm (b ⊗ₜ[A] x))
  rw [D.frontStep_tmul, frontEquiv_symm_tmul, hg]

def stageObj (n : ℕ) : ModuleCat.{u} (power A B (n+1)) := by
  letI := stageModule D n
  exact ModuleCat.of _ (D.obj n)

def frontRing (n : ℕ) : power A B (n+1) →+* power A B (n+2) :=
  (insert A B (n+1) 0).toRingHom

/-- The actual map in Mathlib's scalar-restriction category. -/
def frontArrow (n : ℕ) :
    stageObj D n ⟶ (ModuleCat.restrictScalars (frontRing (A := A) (B := B) n)).obj
      (stageObj D (n+1)) := by
  letI := stageModule D n
  letI := stageModule D (n+1)
  letI : Module (power A B (n+1)) (D.obj (n+1)) :=
    Module.compHom _ (frontRing (A := A) (B := B) n)
  let d : D.obj n →ₗ[power A B (n+1)] D.obj (n+1) :=
    { toFun := D.face n 0
      map_add' := map_add (D.face n 0)
      map_smul' := D.respects n 0 }
  change ModuleCat.of (power A B (n+1)) (D.obj n) ⟶
    ModuleCat.of (power A B (n+1)) (D.obj (n+1))
  exact ModuleCat.ofHom d

def frontAdjoint (n : ℕ) :
    (ModuleCat.extendScalars (frontRing (A := A) (B := B) n)).obj (stageObj D n) ⟶
      stageObj D (n+1) :=
  ((ModuleCat.extendRestrictScalarsAdj (frontRing (A := A) (B := B) n)).homEquiv _ _).symm
    (frontArrow D n)

theorem frontAdjoint_tmul (n : ℕ) (p : power A B (n+2)) (x : D.obj n) :
    letI := stageModule D n
    frontAdjoint D n (p ⊗ₜ[power A B (n+1), frontRing (A := A) (B := B) n] x) =
      D.action (n+1) p (D.face n 0 x) := rfl

/-- Under the cartesian front adjunction, the front comparison used in the
underlying A-linear row is bijective. -/
theorem frontStep_bijective (n : ℕ) [IsIso (frontAdjoint D n)] :
    Function.Bijective (D.frontStep n) := by
  letI : Algebra (power A B (n+1)) (power A B (n+2)) := (insert A B (n+1) 0).toAlgebra
  letI : IsScalarTower A (power A B (n+1)) (power A B (n+2)) :=
    IsScalarTower.of_algebraMap_eq' ((insert A B (n+1) 0).comp_algebraMap.symm)
  letI := stageModule D n
  letI := stageModule_tower D n
  letI := stageModule D (n+1)
  letI := stageModule_tower D (n+1)
  let h : (power A B (n+2) ⊗[power A B (n+1)] D.obj n) →ₗ[power A B (n+2)] D.obj (n+1) :=
    (frontAdjoint D n).hom
  let g := h.restrictScalars A
  have h := frontStep_eq D n g (fun b x => frontAdjoint_tmul D n _ x)
  have hg : Function.Bijective g := by
    constructor
    · exact (ModuleCat.mono_iff_injective (frontAdjoint D n)).mp inferInstance
    · exact (ModuleCat.epi_iff_surjective (frontAdjoint D n)).mp inferInstance
  rw [h]
  exact hg.comp (frontEquiv D n).symm.bijective

/-- A cartesian front row is exact in positive columns once the
independent degree-zero ordinary descent comparison is bijective. -/
theorem exact_of_vertex_and_frontAdjoint [Module.FaithfullyFlat A B]
    (h₀ : Function.Bijective (D.compare 0))
    (hc : ∀ k, IsIso (frontAdjoint D k)) (n : ℕ) :
    Function.Exact (D.differential n) (D.differential (n+1)) := by
  refine D.exact_of_vertex_and_front h₀ (fun k => ?_) n
  letI := hc k
  exact frontStep_bijective D k

end
end GLCAmitsurFrontCartesian
