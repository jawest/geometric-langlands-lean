import GLCAmitsurOverlap
import GLCAmitsurFixedPropagation

/-! Transfer the overlap/triple coface identity to the two maps on
normalized tensors. No counit or effectivity is assumed. -/
open TensorProduct
open scoped TensorProduct
namespace GLCAmitsurNormalizedCoassoc
open GLCAmitsurFixedPropagation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (D : Faces A)

variable (e : B ⊗[A] D.obj 0 ≃ₗ[A] D.obj 1)
variable (f : B ⊗[A] D.obj 1 ≃ₗ[A] D.obj 2)

/-- The normalized opposite component, before proving source B-linearity. -/
def rho : D.obj 0 →ₗ[A] B ⊗[A] D.obj 0 :=
  e.symm.toLinearMap.comp (D.face 0 1)

theorem rho_eq (x : D.obj 0) : rho D e x = e.symm (D.face 0 1 x) := rfl

@[simp] theorem normalize_rho (x : D.obj 0) : e (rho D e x) = D.face 0 1 x :=
  e.apply_symm_apply _

/-- The two triple readouts come from the front coordinate
normalization. Their restriction to the opposite vertex is the
coassociativity identity, by d²d¹=d¹d¹. -/
theorem coassoc
    (middle : ∀ b x, D.face 1 1 (e (b ⊗ₜ[A] x)) = f (b ⊗ₜ[A] D.face 0 0 x))
    (last : ∀ b x, D.face 1 2 (e (b ⊗ₜ[A] x)) = f (b ⊗ₜ[A] D.face 0 1 x))
    (front : ∀ x, D.face 0 0 x = e ((1 : B) ⊗ₜ[A] x))
    (x : D.obj 0) :
    (rho D e).lTensor B (rho D e x) =
      (GLCAmitsurModule.unit A B (D.obj 0)).lTensor B (rho D e x) := by
  let g := (TensorProduct.congr (LinearEquiv.refl A B) e).trans f
  have readLast (y : B ⊗[A] D.obj 0) :
      D.face 1 2 (e y) = g ((rho D e).lTensor B y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul b y =>
      change D.face 1 2 (e (b ⊗ₜ[A] y)) = f (b ⊗ₜ[A] e (rho D e y))
      rw [last, normalize_rho]
  have readMiddle (y : B ⊗[A] D.obj 0) :
      D.face 1 1 (e y) = g ((GLCAmitsurModule.unit A B (D.obj 0)).lTensor B y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul b y =>
      change D.face 1 1 (e (b ⊗ₜ[A] y)) = f (b ⊗ₜ[A] e ((1 : B) ⊗ₜ[A] y))
      rw [middle, front]
  apply g.injective
  rw [← readLast, ← readMiddle, normalize_rho]
  exact LinearMap.congr_fun (D.face_comm 0 1 1 le_rfl) x

section Actual
open GLCAmitsurCofaceAlgebra
variable (S : SemilinearFaces A B)

theorem front_unit (n : ℕ) (x : S.obj n) :
    S.frontStep n ((1 : B) ⊗ₜ[A] x) = S.face n 0 x := by
  rw [S.frontStep_tmul]
  change S.action (n+1) 1 (S.face n 0 x) = _
  rw [map_one]
  rfl

/-- An insertion after the leading factor leaves that leading
coefficient unchanged and acts by the corresponding lower coface. -/
theorem front_succ_face (n : ℕ) (i : Fin (n+2)) (b : B) (x : S.obj n) :
    S.face (n+1) i.succ (S.frontStep n (b ⊗ₜ[A] x)) =
      S.frontStep (n+1) (b ⊗ₜ[A] S.face n i x) := by
  rw [S.frontStep_tmul, S.frontStep_tmul, S.respects]
  have h := LinearMap.congr_fun (S.face_comm n 0 i (Fin.zero_le i)) x
  change S.face (n+1) i.succ (S.face n 0 x) = S.face (n+1) 0 (S.face n i x) at h
  rw [h]
  change S.action (n+2)
    (insert A B (n+1+1) (i.val+1) (b ⊗ₜ[A] (1 : power A B (n+1))))
    (S.face (n+1) 0 (S.face n i x)) = _
  rw [insert_succ_tmul, map_one]

/-- Coassociativity of the actual normalized opposite map follows from
just the first two front comparisons being bijective. -/
theorem actual_coassoc (h₀ : Function.Bijective (S.frontStep 0))
    (h₁ : Function.Bijective (S.frontStep 1)) (x : S.obj 0) :
    let e := LinearEquiv.ofBijective (S.frontStep 0) h₀
    (rho S.toFaces e).lTensor B (rho S.toFaces e x) =
      (GLCAmitsurModule.unit A B (S.obj 0)).lTensor B (rho S.toFaces e x) :=
  coassoc S.toFaces (LinearEquiv.ofBijective (S.frontStep 0) h₀)
    (LinearEquiv.ofBijective (S.frontStep 1) h₁)
    (front_succ_face S 0 0) (front_succ_face S 0 1) (fun x => (front_unit S 0 x).symm) x

/-- The ordinary vertex algebra is B after removing its trailing base factor. -/
def vertexRing (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    B ≃ₐ[A] power A B 1 := (Algebra.TensorProduct.rid A A B).symm

def vertexModule : Module B (S.obj 0) :=
  Module.compHom (S.obj 0) ((S.action 0).comp (vertexRing A B).toAlgHom).toRingHom

theorem vertexTower :
    letI := vertexModule S
    IsScalarTower A B (S.obj 0) := by
  letI := vertexModule S
  refine ⟨fun a b x => ?_⟩
  change S.action 0 (vertexRing A B (a • b)) x =
    a • S.action 0 (vertexRing A B b) x
  rw [map_smul, map_smul, LinearMap.smul_apply]

theorem front_left_action (b : B) (z : B ⊗[A] S.obj 0) :
    S.frontStep 0 (b • z) =
      S.action 1 (b ⊗ₜ[A] (1 : power A B 1)) (S.frontStep 0 z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul c x =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, S.frontStep_tmul, S.frontStep_tmul]
    have h : ((b*c) ⊗ₜ[A] (1 : power A B 1)) =
        (b ⊗ₜ[A] (1 : power A B 1)) * (c ⊗ₜ[A] (1 : power A B 1)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [h, map_mul]
    rfl

theorem front_right_action (b : B) (z : B ⊗[A] S.obj 0) :
    letI := vertexModule S
    letI := vertexTower S
    S.frontStep 0 (GLCAmitsurOverlap.rightScalar A B (S.obj 0) b z) =
      S.action 1 ((1 : B) ⊗ₜ[A] vertexRing A B b) (S.frontStep 0 z) := by
  letI := vertexModule S
  letI := vertexTower S
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c x =>
    rw [GLCAmitsurOverlap.rightScalar_tmul, S.frontStep_tmul, S.frontStep_tmul]
    change S.action 1 (c ⊗ₜ[A] (1 : power A B 1))
      (S.face 0 0 (S.action 0 (vertexRing A B b) x)) = _
    rw [S.respects]
    change S.action 1 (c ⊗ₜ[A] (1 : power A B 1))
      (S.action 1 (insert A B 1 0 (vertexRing A B b)) (S.face 0 0 x)) = _
    rw [insert_zero_apply]
    have h := congrArg (fun z => S.action 1 z (S.face 0 0 x))
      (mul_comm (c ⊗ₜ[A] (1 : power A B 1)) ((1 : B) ⊗ₜ[A] vertexRing A B b))
    simp only [map_mul] at h
    exact h

/-- In front coordinates the opposite vertex map is linear in the
new B-factor. -/
def actualRho (h₀ : Function.Bijective (S.frontStep 0)) :
    letI := vertexModule S
    S.obj 0 →ₗ[B] B ⊗[A] S.obj 0 := by
  letI := vertexModule S
  let e := LinearEquiv.ofBijective (S.frontStep 0) h₀
  exact
    { toFun := rho S.toFaces e
      map_add' := map_add _
      map_smul' := fun b x => by
        change rho S.toFaces e (b • x) = b • rho S.toFaces e x
        apply e.injective
        change e (rho S.toFaces e (b • x)) = S.frontStep 0 (b • rho S.toFaces e x)
        rw [normalize_rho, front_left_action]
        change S.face 0 1 (S.action 0 (vertexRing A B b) x) =
          S.action 1 (b ⊗ₜ[A] (1 : power A B 1)) (e (rho S.toFaces e x))
        rw [normalize_rho, S.respects]
        change S.action 1 (insert A B 1 1 (b ⊗ₜ[A] (1 : A))) (S.face 0 1 x) = _
        rw [insert_succ_tmul, insert_zero_apply]
        rfl }

end Actual
end
end GLCAmitsurNormalizedCoassoc
