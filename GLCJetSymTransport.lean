import GLCJetSymConnection

/-! Transport the connection constraints through the ordinary equivalence.
The resulting tensor is identified on all supplied systems, including
those not initially constructed from connections. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue CategoryTheory
namespace GLCJet.Tower.Sym
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 200000
set_option maxRecDepth 2500
set_option synthInstance.maxSize 128
set_option synthInstance.maxHeartbeats 220000
open Cat Ten

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
  {s : Set R} {A : s → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)] [∀ i, Algebra ℚ (A i)]
variable (U : Atlas k R s A)
open CategoryTheory.MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
local notation "E" => Cat.equivalence U

instance jetMono : MonoidalCategory (JetsObj U) := Monoidal.transport E

@[instance 2000] def diffMono : (E).inverse.Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported E).inverse.Monoidal

@[instance 2000] def intMono : (E).functor.Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported E).functor.Monoidal

instance eqMono : (E).IsMonoidal := by
  letI : (E).symm.IsMonoidal :=
    inferInstanceAs (Monoidal.equivalenceTransported E).symm.IsMonoidal
  exact Equivalence.isMonoidal_symm (E).symm

theorem tensor_system (X Y : JetsObj U) :
    (X ⊗ Y).system = Ten.tensor X.system Y.system := by
  refine (Ten.on_system ((differentiate U).obj X) ((differentiate U).obj Y)).trans ?_
  exact congrArg₂ Ten.tensor (build_extract (cover U X.base) X.system)
    (build_extract (cover U Y.base) Y.system)

theorem endpoint (X Y : JetsObj U) (n : ℕ) :
    (X ⊗ Y).system.iso n = pairIso X.system Y.system n := by
  rw [tensor_system]
  rfl

theorem tensor_arrow {X Y Z W : JetsObj U} (f : X ⟶ Y) (g : Z ⟶ W) :
    (f ⊗ g).1 = TensorProduct.map f.1 g.1 := rfl

theorem diff_tensor (X Y : JetsObj U) :
    (μ (E).inverse X Y).1 = LinearMap.id := rfl

instance integrateMono : (integrate U).Monoidal := intMono U
theorem int_tensor (X Y : Conn U) :
    (μ (integrate U) X Y).1 = (LinearMap.id : (X.base.M ⊗[R] Y.base.M) →ₗ[R] _) := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add _ _ a b => rw [map_add,map_add,a,b]
  | tmul x y => rfl

theorem int_unit : (ε (integrate U)).1 = (LinearMap.id : R →ₗ[R] R) := rfl
theorem diff_unit : (ε (E).inverse).1 = LinearMap.id := rfl
end
end GLCJet.Tower.Sym
