import GLCJetTenComparison
import GLCJetTenNatural

/-! Tensor objects for the fixed atlas. The product bases are induced
from the original frames. No third frame or transition is part of the input. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Tower.Ten
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 230000
open LocalChart Glue Law Unframe
attribute [local instance] Glue.pullModule

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
  {s : Set R} {A : s → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)] [∀ i, Algebra ℚ (A i)]
open Cat CategoryTheory
variable {U : Atlas k R s A}

def flatten (B m n : Type) [CommRing B] : (n → m → B) ≃ₗ[B] (m × n → B) where
  toFun f ij := f ij.2 ij.1
  invFun g j i := g (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tensorBase (X Y : Framed (R := R) (A := A)) : Framed (R := R) (A := A) where
  M := X.M ⊗[R] Y.M
  m := X.m × Y.m
  frame i :=
    (AlgebraTensorModule.distribBaseChange R (A i) X.M Y.M).trans
      ((TensorProduct.congr (X.frame i) (Y.frame i)).trans
        ((piScalarRight (A i) (A i) (X.m → A i) Y.m).trans (flatten (A i) X.m Y.m)))

def tensorObj (X Y : Conn U) : Conn U where
  base := tensorBase X.base Y.base
  op := (exists_tensor (cover U X.base) (cover U Y.base)
    (cover U (tensorBase X.base Y.base)) X.op Y.op).exists.choose

theorem tensor_formula (X Y : Conn U) :
    Formula X.op.op Y.op.op (tensorObj X Y).op.op :=
  (exists_tensor (cover U X.base) (cover U Y.base)
    (cover U (tensorBase X.base Y.base)) X.op Y.op).exists.choose_spec

local notation "I" => Cat.integrate U

theorem at_jet (X Y : Conn U) (d : ℕ) :
    ((I).obj (tensorObj X Y)).system.iso d =
      pairIso ((I).obj X).system ((I).obj Y).system d :=
  transport_eq (cover U X.base) (cover U Y.base) (cover U (tensorBase X.base Y.base))
    X.op Y.op (tensorObj X Y).op (tensor_formula X Y) d

theorem on_system (X Y : Conn U) :
    ((I).obj (tensorObj X Y)).system = tensor ((I).obj X).system ((I).obj Y).system :=
  system_ext (at_jet X Y)

variable {X X' Y Y' : Conn U} (f : X ⟶ X') (g : Y ⟶ Y')

theorem natural_square (d : ℕ) :
    Square ((I).obj (tensorObj X Y)).system ((I).obj (tensorObj X' Y')).system
      (TensorProduct.map f.1 g.1) d := by
  rw [on_system,on_system]
  exact natural f.1 g.1 d (((I).map f).2 d) (((I).map g).2 d)

def tensorMap : tensorObj X Y ⟶ tensorObj X' Y' :=
  ⟨TensorProduct.map f.1 g.1,
    (build_horizontal (cover U (tensorObj X Y).base) (cover U (tensorObj X' Y').base)
      (tensorObj X Y).op (tensorObj X' Y').op _).mpr (natural_square f g)⟩

theorem on_arrows : ((I).map (tensorMap f g)).1 =
    TensorProduct.map ((I).map f).1 ((I).map g).1 := rfl

end
end GLCJet.Tower.Ten
