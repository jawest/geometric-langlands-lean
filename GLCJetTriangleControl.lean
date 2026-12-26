import GLCJetEtaleTriangle
import GLCJetEtaleRectangleTest
import Mathlib.Algebra.TrivSqZeroExt

namespace GLCJet.Triangle
open Rectangle OneVariable Translation Finset TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 1400

variable {B R : Type} [CommRing B] [Algebra ℚ B] [CommRing R]
variable {m : Type*} [Fintype m] [DecidableEq m]

theorem order_two (d e : Derivation ℚ B B) (U V : Matrix m m B)
    (f : B →+* R) {s t : R} (hs : s^2 = 0) (ht : t^2 = 0) :
    eval d e U V 2 f s t = 1 + s • f.mapMatrix U + t • f.mapMatrix V +
      (t*s) • f.mapMatrix (V.map d + U * V) := by
  have xx : term d e U V 1 0 = U := first d U
  have yy : term d e U V 0 1 = V := first e V
  have xy : term d e U V 1 1 = V.map d + U * V := by
    rw [term,first]
    simpa [OneVariable.iter] using (show along d U V = V.map d + U * V from rfl)
  simp only [eval,sum_range_succ,range_zero,sum_empty,zero_add,
    Finset.Nat.sum_antidiagonal_succ,Finset.Nat.antidiagonal_zero,sum_singleton,
    zero_add,show term d e U V 0 0 = 1 from rfl,xx,yy,xy,map_one,
    pow_zero,pow_one,hs,ht,mul_one,one_mul,zero_smul,one_smul]
  abel

variable [Algebra (MvPolynomial (Fin 2) ℚ) B]
  [IsScalarTower ℚ (MvPolynomial (Fin 2) ℚ) B]
  [Algebra.FormallyEtale (MvPolynomial (Fin 2) ℚ) B]
local notation "x" => coordinate ℚ B 0
local notation "D" => axis ℚ B 0
local notation "E" => axis ℚ B 1

def discrepancy (f g : B →+* R) (s t : R) : R :=
  let T := eval D E upper (row x) 2
  (T f s 0 * T g 0 t - T f s t) 0 1

theorem defect [Nontrivial B] (f g : B →+* R) {s t : R}
    (hs : s^2 = 0) (ht : t^2 = 0) :
    discrepancy f g s t = t * (g x - f x - s) := by
  dsimp only [discrepancy]
  rw [order_two _ _ _ _ _ hs (by simp),order_two _ _ _ _ _ (by simp) ht,
    order_two _ _ _ _ _ hs ht,(noncommuting_control (B := B)).2.1]
  simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,RingHom.mapMatrix_apply,
    Matrix.map_apply,upper,row]
  ring

local notation "A" => TrivSqZeroExt ℚ ℚ
local notation "S" => TrivSqZeroExt A A

def firstStep : S := inl (inr (1:ℚ) : A)
def secondStep : S := inr (1:A)

theorem cross : firstStep^2 = 0 ∧ secondStep^2 = 0 ∧ secondStep * firstStep ≠ 0 := by
  refine ⟨?_,?_,?_⟩
  · rw [firstStep,sq,inl_mul_inl,inr_mul_inr,inl_zero]
  · simp [secondStep,sq]
  · intro h
    have a := congrArg (fun z : S => z.snd.snd) h
    simp [firstStep,secondStep] at a

local notation "P" => MvPolynomial (Fin 2) ℚ

theorem planeEtale : Algebra.FormallyEtale P P := by
  constructor
  intro T _ _ J _
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨Algebra.ofId P T,Subsingleton.elim _ _⟩⟩

attribute [local instance] planeEtale

def atX (a : S) : P →+* S :=
  MvPolynomial.eval₂Hom (algebraMap ℚ S) (fun i => if i = 0 then a else 0)

theorem atX_coord (a : S) : atX a (coordinate ℚ P 0) = a := by
  change MvPolynomial.eval₂Hom (algebraMap ℚ S) (fun i : Fin 2 => if i = 0 then a else 0)
    (MvPolynomial.X 0) = a
  rw [MvPolynomial.eval₂Hom_X']
  rfl

/-- On the rational plane, starting at (0,0), the second step must read
the coefficient at (s,0). Freezing it at the origin loses exactly ts. -/
theorem signed :
    discrepancy (atX 0) (atX firstStep) firstStep secondStep = 0 ∧
    discrepancy (atX 0) (atX 0) firstStep secondStep = -(secondStep * firstStep) ∧
    -(secondStep * firstStep) ≠ 0 := by
  rw [defect _ _ cross.1 cross.2.1,defect _ _ cross.1 cross.2.1,
    atX_coord,atX_coord,sub_zero,sub_self,mul_zero,sub_self,zero_sub,mul_neg]
  exact ⟨rfl, rfl, neg_ne_zero.mpr cross.2.2⟩

theorem control_cocycle [Nontrivial B] (n : ℕ) :
    EtalePolynomialFaces.actualCocycle ℚ B n (transport ℚ B upper (row x) n) :=
  cocycle ℚ B _ _ (noncommuting_control (B := B)).2.2.1 n

end
end GLCJet.Triangle
