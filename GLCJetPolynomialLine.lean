import GLCJetScalarCrosswalk
import GLCJetEtaleExistence

/-! A nonconstant potential on the regular line, in the actual second
principal parts. The source action is the second endpoint. -/
namespace GLCJet.PolynomialLine
open TensorProduct KaehlerDifferential GLCCurveExterior GLCCurveConnectionGlue
open OneVariable Translation EtalePolynomialFaces
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 2800
set_option maxRecDepth 3000

abbrev B := MvPolynomial (Fin 1) ℚ
def x : B := MvPolynomial.X 0
local instance : Algebra.FormallyEtale B B :=
  ⟨fun {_} _ _ _ _ => ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun _ => ⟨Algebra.ofId B _,Subsingleton.elim _ _⟩⟩⟩

def form := x • D ℚ B x

def line : B →+ (Ω[B⁄ℚ] ⊗[B] B) where
  toFun a := Tower.Sym.scalarOp ℚ B a + form ⊗ₜ[B] a
  map_zero' := by simp
  map_add' a b := by rw [map_add,tmul_add,add_add_add_comm]

theorem rule : Leibniz ℚ B B line := by
  intro a b
  change Tower.Sym.scalarOp ℚ B (a • b) + form ⊗ₜ[B] (a • b) =
    a • (Tower.Sym.scalarOp ℚ B b + form ⊗ₜ[B] b) + D ℚ B a ⊗ₜ[B] b
  rw [Tower.Sym.scalar_rule ℚ B a b,smul_add,tmul_smul,
    add_right_comm]

theorem frame : line 1 = form ⊗ₜ[B] (1:B) := by
  change Tower.Sym.scalarOp ℚ B 1 + _ = _
  rw [Tower.Sym.scalar_one,zero_add]

theorem flat : GLCCurveFlat.Flat line rule := by
  intro a
  have h : a = a • (1:B) := (mul_one a).symm
  rw [h,map_smul]
  change a • GLCCurveFlat.nextD line rule (line 1) = 0
  have closed : dOne ℚ B form = 0 := by
    rw [form,dOne_smul,dOne_D,ChartForms.wedge_diag,smul_zero,zero_add]
  rw [frame,GLCCurveFlat.extend_tmul,closed,frame,GLCCurveFlat.left_tmul,
    ChartForms.wedge_diag,zero_tmul,sub_self,smul_zero]

def U : Matrix Unit Unit B := fun _ _ => x
abbrev J := LocalChart.Jets ℚ B 2
def T : J := transport ℚ B U 2 () ()
local notation "L" => LocalChart.left ℚ B 2
local notation "P" => LocalChart.right ℚ B 2
def e := P x - L x

theorem normalized :
    IsUnit (transport ℚ B U 2) ∧
    (actualPairRestrict ℚ B (show 0 ≤ 2 by decide)).mapMatrix (transport ℚ B U 2) = 1 ∧
    actualCocycle ℚ B 2 (transport ℚ B U 2) := all_orders ℚ B U 2

/-- The equality is in the actual triple quotient. -/
def ThreeLaw (k R : Type) [CommRing k] [CommRing R] [Algebra k R] (n : ℕ)
    (z : LocalChart.Jets k R n) : Prop :=
  TripleChart.edgeJet k R n 0 1 z * TripleChart.edgeJet k R n 1 2 z =
    TripleChart.edgeJet k R n 0 2 z

theorem single_entry (k R : Type) [CommRing k] [CommRing R] [Algebra k R] (n : ℕ)
    (M : Matrix Unit Unit (actualPair k R n)) (hc : actualCocycle k R n M) :
    ThreeLaw k R n (M () ()) := by
  have h := congrArg (fun A => A () ()) hc
  unfold ThreeLaw
  simpa only [Matrix.mul_apply,Fintype.sum_unique] using h

theorem cocycle : ThreeLaw ℚ B 2 T := single_entry ℚ B 2 _ normalized.2.2

def cutOne := actualPairRestrict ℚ B (show 1 ≤ 2 by decide)
local notation "inc" => Diagonal.cotangentInclusion ℚ B
theorem first_form : cutOne T = 1 + inc form := by
  have h := congrArg (fun A => A () ()) (first_jet ℚ B U (show 1 ≤ 2 by decide))
  change cutOne T = (1 : Matrix Unit Unit (Diagonal.Parts ℚ B)) () () +
      inc (D ℚ B x) * Diagonal.left ℚ B x at h
  rw [h,Matrix.one_apply_eq,form,Diagonal.cotangent_left,mul_comm]

/-- Read the actual output on every section in the target frame. -/
theorem recover (a : B) :
    Reverse.coeff ℚ B (cutOne (Tower.ScalarCheck.output ℚ B 2 a * T)) ⊗ₜ[B] (1:B) =
      line a := by
  rw [Tower.ScalarCheck.output_eq,map_mul,first_form]
  change Reverse.coeff ℚ B ((LocalChart.right ℚ B 1).toRingHom a * (1 + inc form))
    ⊗ₜ[B] (1:B) = D ℚ B a ⊗ₜ[B] (1:B) + form ⊗ₜ[B] a
  have c : Reverse.coeff ℚ B 1 = 0 := by
    simpa only [map_one,Derivation.map_one_eq_zero] using Tower.ScalarCheck.right_coeff ℚ B 1
  have z : LocalChart.aug ℚ B 1 (inc form) = 0 := Diagonal.cotangent_aug ℚ B form
  rw [Reverse.coeff_right,map_add,c,Reverse.coeff_inc,zero_add,map_add,map_one,z,add_zero,
    one_smul,add_tmul,TensorProduct.smul_tmul,smul_eq_mul,mul_one,add_comm]

def q : B := (2:ℚ)⁻¹ • (1 + x*x)
theorem second_term : terms (direction ℚ B) U 2 () () = q := by
  let δ := direction ℚ B
  have h : δ x = 1 := direction_coord ℚ B
  change ((1:ℚ)+1)⁻¹ • (along δ U (terms δ U 1) () ()) = q
  rw [first]
  change ((1:ℚ)+1)⁻¹ • (δ x + (U*U) () ()) = q
  rw [h,Matrix.mul_apply,Fintype.sum_unique]
  norm_num [q,U]

theorem expansion : T = 1 + e * L x + e^2 * L q := by
  unfold T transport Translation.pair sumAt series
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
  let c := terms (direction ℚ B) U
  change e^0 * L (c 0 () ()) + e^1 * L (c 1 () ()) + e^2 * L (c 2 () ()) = _
  rw [pow_zero,one_mul,pow_one,show c 0 () () = 1 from Matrix.one_apply_eq _,
    map_one,show c 1 () () = x by unfold c; rw [first]; rfl,
    show c 2 () () = q from second_term]
end
end GLCJet.PolynomialLine
