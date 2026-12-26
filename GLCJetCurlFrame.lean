import GLCJetReverseComparison

/-! Reading a supplied first-order transport in the basis of a free
module identifies its infinitesimal entries with the directions of the
connection extracted by the intrinsic diagonal splitting. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Curl
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 2500
set_option synthInstance.maxHeartbeats 220000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
variable {m : Type} [Fintype m] [DecidableEq m]
local notation "L" => AlgHom.toRingHom (left k A 1)
local notation "P" => AlgHom.toRingHom (right k A 1)
local notation "V" => (m → A)
local notation "J" => Jets k A 1
local notation "π₁" => GraphShear.cut k A (show 1 ≤ 2 by decide)

def column {B : Type} [CommRing B] (p : A →+* B) (m : Type) [Fintype m] [DecidableEq m] :
    Pull p (m → A) ≃ₗ[B] (m → B) :=
  letI := p.toAlgebra
  piScalarRight A B B m

theorem column_gen {B : Type} [CommRing B] (p : A →+* B) (x : V) (i : m) :
    column p m (gen p x) i = p (x i) := by
  letI := p.toAlgebra
  simp only [column,gen,piScalarRight_apply,piScalarRightHom_tmul,Algebra.smul_def,mul_one]
  rfl

def entries (E : Pull P V ≃ₗ[J] Pull L V) : Matrix m m J :=
  Matrix.of fun a b => column L m (E (gen P (Pi.single b 1))) a

variable [Algebra (MvPolynomial (Fin 2) k) A] [IsScalarTower k (MvPolynomial (Fin 2) k) A]
  [Algebra.FormallyEtale (MvPolynomial (Fin 2) k) A]

theorem read_column (i : Fin 2) (a : m) (z : Pull L V) :
    ChartForms.component k A i (Reverse.peel k A V z) a =
      (Rectangle.axis k A i).liftKaehlerDifferential (Reverse.coeff k A (column L m z a)) := by
  induction z using Reverse.pull_induct L with
  | hz => simp
  | ha x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]
  | hg b x =>
    rw [Reverse.peel_pure,ChartForms.component_pure,map_smul,Pi.smul_apply,smul_eq_mul,
      Pi.smul_apply,smul_eq_mul,column_gen,mul_comm b,Reverse.coeff_left,map_smul,
      smul_eq_mul,mul_comm]

theorem read_matrix (E : Pull P V ≃ₗ[J] Pull L V) (i : Fin 2) :
    ChartForms.coefficients k A (Reverse.recover k A E) i = (entries E).map
      (fun z => (Rectangle.axis k A i).liftKaehlerDifferential (Reverse.coeff k A z)) := by
  apply Matrix.ext
  intro a b
  exact read_column i a (E (gen P (Pi.single b 1)))

end
end GLCJet.Curl
