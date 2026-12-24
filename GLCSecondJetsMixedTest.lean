import GLCSecondJetsDiagonal
import GLCSecondJetsParameters
import Mathlib.Algebra.MvPolynomial.Eval

open Algebra TensorProduct TrivSqZeroExt GLCSecondOrderControl
namespace GLCJet.SecondDiagonal.Test
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 220000

abbrev P := MvPolynomial (Fin 2) ℚ
local notation "x" => (MvPolynomial.X 0 : P)
local notation "y" => (MvPolynomial.X 1 : P)

def residue : B →ₐ[ℚ] ℚ := (fstHom ℚ ℚ ℚ).comp (fstHom ℚ D D)

local notation "NilIdeal" => RingHom.ker residue.toRingHom

theorem nil_decompose (z : B) (hz : z ∈ NilIdeal) :
    ∃ a b : B, z = a*s + b*t := by
  have h : z.fst.fst = 0 := hz
  refine ⟨⟨⟨z.fst.snd,0⟩,0⟩, ⟨z.snd,0⟩, ?_⟩
  apply TrivSqZeroExt.ext
  · apply TrivSqZeroExt.ext <;>
      simp [h,s,t,inner,fst_mul,snd_mul,op_smul_eq_smul,smul_eq_mul]
  · simp [s,t,inner,fst_mul,snd_mul,op_smul_eq_smul,smul_eq_mul]

theorem nil_cube : NilIdeal ^ 3 ≤ ⊥ := by
  rw [show NilIdeal ^ 3 = (NilIdeal * NilIdeal) * NilIdeal by rw [Submodule.pow_succ (n := 2), Submodule.pow_succ (n := 1), Submodule.pow_one]]
  apply Submodule.mul_le.mpr
  intro ab hab c hc
  refine Submodule.mul_induction_on (M := NilIdeal) (N := NilIdeal)
    (C := fun z => z * c ∈ (⊥ : Ideal B)) hab ?_ ?_
  · intro a ha b hb
    obtain ⟨a₁,a₂,rfl⟩ := nil_decompose a ha
    obtain ⟨b₁,b₂,rfl⟩ := nil_decompose b hb
    obtain ⟨c₁,c₂,rfl⟩ := nil_decompose c hc
    exact Ideal.mem_bot.mpr (triple_zero a₁ a₂ b₁ b₂ c₁ c₂)
  · intro ab₁ ab₂ h₁ h₂
    rw [add_mul]
    exact add_mem h₁ h₂

def eval0 : P →ₐ[ℚ] B := MvPolynomial.aeval (![0,0] : Fin 2 → B)
def eval1 : P →ₐ[ℚ] B := MvPolynomial.aeval (![s,0] : Fin 2 → B)
def eval2 : P →ₐ[ℚ] B := MvPolynomial.aeval (![s,t] : Fin 2 → B)

def center : P →ₐ[ℚ] ℚ := MvPolynomial.aeval (fun _ => 0)

theorem eval0_center : residue.comp eval0 = center := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [eval0, center]

theorem eval1_center : residue.comp eval1 = center := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [eval1, center, residue, s, inner]

theorem eval2_center : residue.comp eval2 = center := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [eval2, center, residue, s, t, inner]

def evalThree : Three ℚ P →ₐ[ℚ] B := threeMap ℚ P (C := B) eval0 eval1 eval2

theorem evalThree_residue :
    residue.comp evalThree = center.comp (collapse ℚ P) := by
  apply Algebra.TensorProduct.ext'
  intro a bc
  induction bc using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    change residue (evalThree (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] c))) =
      center (collapse ℚ P (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] c)))
    rw [evalThree, threeMap_tmul, collapse_tmul]
    simp only [map_mul]
    rw [← AlgHom.comp_apply, eval0_center, ← AlgHom.comp_apply, eval1_center,
      ← AlgHom.comp_apply, eval2_center]
  | add b c hb hc =>
    simpa only [tmul_add, map_add] using congrArg₂ (· + ·) hb hc

theorem evalThree_comm :
    residue.toRingHom.comp evalThree.toRingHom =
      center.toRingHom.comp (collapse ℚ P).toRingHom :=
  congrArg AlgHom.toRingHom evalThree_residue

def evalQuotient : TripleParts ℚ P →+* B :=
  quotientEvaluation ℚ P (C := B) (E := ℚ)
    evalThree.toRingHom residue.toRingHom center.toRingHom evalThree_comm nil_cube

theorem evalQuotient_repr (z : Three ℚ P) :
    evalQuotient (tripleQuotient ℚ P z) = evalThree.toRingHom z := by
  rfl

def dx : Three ℚ P := point1 ℚ P x - point0 ℚ P x
def dy : Three ℚ P := point2 ℚ P y - point1 ℚ P y

theorem eval_dx : evalThree dx = s := by
  unfold dx
  rw [map_sub]
  change evalThree ((1 : P) ⊗ₜ[ℚ] (x ⊗ₜ[ℚ] (1 : P))) -
    evalThree (x ⊗ₜ[ℚ] ((1 : P) ⊗ₜ[ℚ] (1 : P))) = s
  simp [evalThree, threeMap_tmul, eval0, eval1]

theorem eval_dy : evalThree dy = t := by
  unfold dy
  rw [map_sub]
  change evalThree ((1 : P) ⊗ₜ[ℚ] ((1 : P) ⊗ₜ[ℚ] y)) -
    evalThree ((1 : P) ⊗ₜ[ℚ] (y ⊗ₜ[ℚ] (1 : P))) = t
  simp [evalThree, threeMap_tmul, eval1, eval2]

theorem actual_mixed_nonzero :
    tripleQuotient ℚ P (dx * dy) ≠ 0 := by
  intro e
  have he := congrArg evalQuotient e
  rw [evalQuotient_repr, map_zero] at he
  rw [map_mul] at he
  change evalThree dx * evalThree dy = 0 at he
  rw [eval_dx, eval_dy] at he
  exact mixed_nonzero he
end
end GLCJet.SecondDiagonal.Test
