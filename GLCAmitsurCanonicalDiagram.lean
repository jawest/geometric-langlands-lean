import GLCAmitsurTotalNaturality

/-! The actual canonical strict Amitsur diagram of a base complex. -/
open CategoryTheory TensorProduct
open scoped TensorProduct
namespace GLCAmitsurCanonicalDiagram
open GLCAmitsurCofaceAlgebra GLCAmitsurCohomologyRows
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable {A : Type u} [CommRing A]

/-- Tensor with an indicated A-module, over the base A. -/
def tensorFunctor (P : ModuleCat.{u} A) : ModuleCat.{u} A ⥤ ModuleCat.{u} A where
  obj M := ModuleCat.of A (P ⊗[A] M)
  map f := ModuleCat.ofHom (f.hom.lTensor P)
  map_id _ := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro p x
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro p x
    rfl

instance tensorFunctor_additive (P : ModuleCat.{u} A) : (tensorFunctor P).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro p x
    change p ⊗ₜ[A] (f x+g x) = p ⊗ₜ[A] f x + p ⊗ₜ[A] g x
    exact TensorProduct.tmul_add _ _ _

def tensorNat {P Q : ModuleCat.{u} A} (g : P →ₗ[A] Q) :
    tensorFunctor P ⟶ tensorFunctor Q where
  app M := ModuleCat.ofHom (g.rTensor M)
  naturality _ _ f := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro p x
    rfl

variable {B : Type u} [CommRing B] [Algebra A B]
local notation "up" => ComplexShape.up ℕ
variable (X : Complex A)

abbrev scalarObj (p : ℕ) := ModuleCat.of A (power A B (p+1))

def obj (p : ℕ) : Complex A :=
  ((tensorFunctor (scalarObj (A := A) (B := B) p)).mapHomologicalComplex up).obj X

def tensoredMap {p r : ℕ} (f : power A B (p+1) →ₗ[A] power A B (r+1)) :
    obj (B := B) X p ⟶ obj (B := B) X r :=
  (CategoryTheory.NatTrans.mapHomologicalComplex (tensorNat (P := scalarObj (A := A) (B := B) p) (Q := scalarObj (A := A) (B := B) r)
    f) up).app X

theorem tensoredMap_comp {p r s : ℕ} (f : power A B (p+1) →ₗ[A] power A B (r+1))
    (g : power A B (r+1) →ₗ[A] power A B (s+1)) :
    tensoredMap X f ≫ tensoredMap X g = tensoredMap X (g.comp f) := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b x
  rfl

def action (p : ℕ) : power A B (p+1) →ₐ[A] End (obj (B := B) X p) where
  toFun r := tensoredMap X (LinearMap.mul A (power A B (p+1)) r)
  map_zero' := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b x
    change ((0 : power A B (p+1)) * b) ⊗ₜ[A] x = 0
    rw [zero_mul, TensorProduct.zero_tmul]
  map_one' := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b x
    change ((1 : power A B (p+1)) * b) ⊗ₜ[A] x = b ⊗ₜ[A] x
    rw [one_mul]
  map_add' r s := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b x
    change ((r+s)*b) ⊗ₜ[A] x = (r*b) ⊗ₜ[A] x + (s*b) ⊗ₜ[A] x
    rw [add_mul, TensorProduct.add_tmul]
  map_mul' r s := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b x
    change ((r*s)*b) ⊗ₜ[A] x = (r*(s*b)) ⊗ₜ[A] x
    rw [mul_assoc]
  commutes' a := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b x
    change (algebraMap A (power A B (p+1)) a * b) ⊗ₜ[A] x =
      a • (b ⊗ₜ[A] x)
    rw [TensorProduct.smul_tmul', Algebra.smul_def]

def coface (p : ℕ) (i : Fin (p+2)) : obj (B := B) X p ⟶ obj (B := B) X (p+1) :=
  tensoredMap (p := p) (r := p+1) X (face A B (p+1) i).toLinearMap

theorem coface_comm (p : ℕ) (i j : Fin (p+2)) (hij : i ≤ j) :
    coface (B := B) X p i ≫ coface (B := B) X (p+1) j.succ = coface (B := B) X p j ≫ coface (B := B) X (p+1) i.castSucc := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b x
  change (face A B (p+2) j.succ (face A B (p+1) i b)) ⊗ₜ[A] x =
    (face A B (p+2) i.castSucc (face A B (p+1) j b)) ⊗ₜ[A] x
  exact congrArg (fun y => y ⊗ₜ[A] x)
    (DFunLike.congr_fun (GLCAmitsurCofaceAlgebra.face_comm A B (p+1) i j hij) b)

theorem action_coface (p : ℕ) (i : Fin (p+2)) (r : power A B (p+1)) :
    action X p r ≫ coface (B := B) X p i =
      coface (B := B) X p i ≫ action X (p+1) (face A B (p+1) i r) := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b x
  change face A B (p+1) i (r*b) ⊗ₜ[A] x =
    (face A B (p+1) i r * face A B (p+1) i b) ⊗ₜ[A] x
  rw [map_mul]

/-- Canonical strict diagram from base scalar extension at every stage. -/
def diagram : Diagram A B where
  obj := obj (B := B) X
  face := coface (B := B) X
  face_comm := coface_comm (B := B) X
  action := action X
  respects := action_coface (B := B) X

end
end GLCAmitsurCanonicalDiagram
