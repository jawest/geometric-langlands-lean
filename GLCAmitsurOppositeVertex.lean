import GLCAmitsurFrontCartesian
import GLCAmitsurNormalizedCoassoc
import GLCAmitsurCounitFromOverlap
import GLCAmitsurEffective

/-! The opposite vertex comparison in ordinary B⊗B coordinates. -/
open CategoryTheory TensorProduct
open scoped TensorProduct ChangeOfRings
namespace GLCAmitsurOppositeVertex
open GLCAmitsurCofaceAlgebra GLCAmitsurCofaceFlat GLCAmitsurFixedPropagation
  GLCAmitsurFrontCartesian GLCAmitsurFrontTensor GLCAmitsurNormalizedCoassoc
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (D : SemilinearFaces A B)

def oppositeRing (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    power A B 1 →+* power A B 2 := (insert A B 1 1).toRingHom

def oppositeArrow :
    stageObj D 0 ⟶ (ModuleCat.restrictScalars (oppositeRing A B)).obj
      (stageObj D 1) := by
  letI := stageModule D 0
  letI := stageModule D 1
  letI : Module (power A B 1) (D.obj 1) := Module.compHom _ (oppositeRing A B)
  let d : D.obj 0 →ₗ[power A B 1] D.obj 1 :=
    { toFun := D.face 0 1
      map_add' := map_add (D.face 0 1)
      map_smul' := D.respects 0 1 }
  change ModuleCat.of (power A B 1) (D.obj 0) ⟶ ModuleCat.of (power A B 1) (D.obj 1)
  exact ModuleCat.ofHom d

def oppositeAdjoint :
    (ModuleCat.extendScalars (oppositeRing A B)).obj (stageObj D 0) ⟶ stageObj D 1 :=
  ((ModuleCat.extendRestrictScalarsAdj (oppositeRing A B)).homEquiv _ _).symm (oppositeArrow D)

theorem oppositeAdjoint_tmul (p : power A B 2) (x : D.obj 0) :
    letI := stageModule D 0
    oppositeAdjoint D (p ⊗ₜ[power A B 1, oppositeRing A B] x) =
      D.action 1 p (D.face 0 1 x) := rfl

/-- The opposite Cartesian map adjoins B in the other slot. -/
def oppositeEquiv :
    letI : Algebra (power A B 1) (power A B 2) := (insert A B 1 1).toAlgebra
    letI := stageModule D 0
    (power A B 2 ⊗[power A B 1] D.obj 0) ≃ₗ[A] B ⊗[A] D.obj 0 := by
  letI : Algebra (power A B 1) (power A B 2) := (insert A B 1 1).toAlgebra
  letI : IsScalarTower A (power A B 1) (power A B 2) :=
    IsScalarTower.of_algebraMap_eq' ((insert A B 1 1).comp_algebraMap.symm)
  letI := stageModule D 0
  letI := stageModule_tower D 0
  let e := TensorProduct.congr (baseChangeLinear A B 1 1).symm
    (LinearEquiv.refl (power A B 1) (D.obj 0))
  exact (e.restrictScalars A).trans (cancel A B (power A B 1) (D.obj 0))

theorem oppositeEquiv_symm_tmul (b : B) (x : D.obj 0) :
    letI : Algebra (power A B 1) (power A B 2) := (insert A B 1 1).toAlgebra
    letI := stageModule D 0
    (oppositeEquiv D).symm (b ⊗ₜ[A] x) =
      (show power A B 2 from (1 : B) ⊗ₜ[A] vertexRing A B b) ⊗ₜ[power A B 1] x := by
  letI : Algebra (power A B 1) (power A B 2) := (insert A B 1 1).toAlgebra
  letI := stageModule D 0
  change (baseChange A B 1 1 ((1 : power A B 1) ⊗ₜ[A] b)) ⊗ₜ[power A B 1] x = _
  change (moveFront A B 1 1 (b ⊗ₜ[A] ((1 : B) ⊗ₜ[A] (1 : A)))) ⊗ₜ[power A B 1] x = _
  rw [moveFront_succ, moveFront_zero]
  rfl

/-- The A-linear opposite map normalized by the front equivalence. -/
def theta (h₀ : Function.Bijective (D.frontStep 0)) : B ⊗[A] D.obj 0 →ₗ[A] B ⊗[A] D.obj 0 := by
  letI : Algebra (power A B 1) (power A B 2) := (insert A B 1 1).toAlgebra
  letI : IsScalarTower A (power A B 1) (power A B 2) :=
    IsScalarTower.of_algebraMap_eq' ((insert A B 1 1).comp_algebraMap.symm)
  letI := stageModule D 0
  letI := stageModule_tower D 0
  letI := stageModule D 1
  letI := stageModule_tower D 1
  let g : (power A B 2 ⊗[power A B 1] D.obj 0) →ₗ[power A B 2] D.obj 1 := (oppositeAdjoint D).hom
  exact (LinearEquiv.ofBijective (D.frontStep 0) h₀).symm.toLinearMap.comp
    ((g.restrictScalars A).comp (oppositeEquiv D).symm.toLinearMap)

theorem theta_read (h₀ : Function.Bijective (D.frontStep 0)) (b : B) (x : D.obj 0) :
    letI := vertexModule D
    letI := vertexTower D
    theta D h₀ (b ⊗ₜ[A] x) =
      GLCAmitsurOverlap.rightScalar A B (D.obj 0) b (actualRho D h₀ x) := by
  letI := vertexModule D
  letI := vertexTower D
  letI : Algebra (power A B 1) (power A B 2) := (insert A B 1 1).toAlgebra
  letI := stageModule D 0
  let e := LinearEquiv.ofBijective (D.frontStep 0) h₀
  apply e.injective
  change e (e.symm (oppositeAdjoint D ((oppositeEquiv D).symm (b ⊗ₜ[A] x)))) =
    D.frontStep 0 (GLCAmitsurOverlap.rightScalar A B (D.obj 0) b (rho D.toFaces e x))
  rw [LinearEquiv.apply_symm_apply, oppositeEquiv_symm_tmul, oppositeAdjoint_tmul,
    front_right_action]
  change _ = D.action 1 ((1 : B) ⊗ₜ[A] vertexRing A B b) (e (rho D.toFaces e x))
  rw [normalize_rho]

theorem theta_surjective (h₀ : Function.Bijective (D.frontStep 0)) [IsIso (oppositeAdjoint D)] :
    Function.Surjective (theta D h₀) := by
  letI : Algebra (power A B 1) (power A B 2) := (insert A B 1 1).toAlgebra
  letI := stageModule D 0
  exact (LinearEquiv.ofBijective (D.frontStep 0) h₀).symm.surjective.comp
    (((ModuleCat.epi_iff_surjective (oppositeAdjoint D)).mp inferInstance).comp
      (oppositeEquiv D).symm.surjective)

/-- The two degree-zero overlap adjoints and the triple front map
give actual ordinary descent data at the vertex. -/
def vertexDatum (h₀ : Function.Bijective (D.frontStep 0))
    (h₁ : Function.Bijective (D.frontStep 1)) [IsIso (oppositeAdjoint D)] :
    letI := vertexModule D
    letI := vertexTower D
    GLCAmitsurCoaction.Datum A B (D.obj 0) := by
  letI := vertexModule D
  letI := vertexTower D
  exact GLCAmitsurCounitFromOverlap.datumOfOverlap A B (D.obj 0)
    (actualRho D h₀) (theta D h₀) (theta_read D h₀) (theta_surjective D h₀)
    (actual_coassoc D h₀ h₁)

/-- The old invariant submodule is exactly the propagating equalizer. -/
theorem vertexFixed_eq (h₀ : Function.Bijective (D.frontStep 0))
    (h₁ : Function.Bijective (D.frontStep 1)) [IsIso (oppositeAdjoint D)] :
    letI := vertexModule D
    letI := vertexTower D
    D.toFaces.fixed = GLCAmitsurCoaction.invariants A B (D.obj 0) (vertexDatum D h₀ h₁) := by
  letI := vertexModule D
  letI := vertexTower D
  let e := LinearEquiv.ofBijective (D.frontStep 0) h₀
  apply Submodule.ext
  intro x
  change ((D.face 0 0 - D.face 0 1) x = 0) ↔
    rho D.toFaces e x = (1 : B) ⊗ₜ[A] x
  rw [LinearMap.sub_apply, sub_eq_zero]
  constructor
  · intro h
    apply e.injective
    rw [normalize_rho]
    change D.face 0 1 x = D.frontStep 0 ((1 : B) ⊗ₜ[A] x)
    rw [front_unit]
    exact h.symm
  · intro h
    rw [← front_unit D 0 x]
    change e ((1 : B) ⊗ₜ[A] x) = D.face 0 1 x
    rw [← h, normalize_rho]

/-- The vertex comparison is not an additional assumption: the
ordinary flat recovery theorem applies to the constructed datum. -/
theorem vertexCompare_bijective [Module.Flat A B]
    (h₀ : Function.Bijective (D.frontStep 0))
    (h₁ : Function.Bijective (D.frontStep 1)) [IsIso (oppositeAdjoint D)] :
    Function.Bijective (D.compare 0) := by
  letI := vertexModule D
  letI := vertexTower D
  let G := vertexDatum D h₀ h₁
  let eqFixed := vertexFixed_eq D h₀ h₁
  let e := (TensorProduct.congr (vertexRing A B).symm.toLinearEquiv
    (LinearEquiv.ofEq _ _ eqFixed)).trans
      ((GLCAmitsurEffective.recover A B (D.obj 0) G).restrictScalars A)
  have h : D.compare 0 = e.toLinearMap := by
    apply TensorProduct.ext'
    intro p x
    change D.compare 0 (p ⊗ₜ[A] x) = GLCAmitsurEffective.recover A B (D.obj 0) G
      ((vertexRing A B).symm p ⊗ₜ[A] (LinearEquiv.ofEq _ _ eqFixed) x)
    rw [D.compare_tmul, GLCAmitsurEffective.recover_tmul]
    change D.action 0 p x = D.action 0 (vertexRing A B ((vertexRing A B).symm p)) x
    rw [AlgEquiv.apply_symm_apply]
  rw [h]
  exact e.bijective

/-- Strict cartesian Amitsur rows are exact in positive columns. Only
front adjoints and the opposite vertex adjoint are used. -/
theorem cartesianExact [Module.FaithfullyFlat A B] [IsIso (oppositeAdjoint D)]
    (hf : ∀ k, IsIso (frontAdjoint D k)) (n : ℕ) :
    Function.Exact (D.differential n) (D.differential (n+1)) := by
  have fronts (k : ℕ) : Function.Bijective (D.frontStep k) := by
    letI := hf k
    exact frontStep_bijective D k
  exact exact_of_vertex_and_frontAdjoint D (vertexCompare_bijective D (fronts 0) (fronts 1)) hf n

end
end GLCAmitsurOppositeVertex
