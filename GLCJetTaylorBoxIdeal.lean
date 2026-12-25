import GLCJetTaylorStep
import GLCSecondJetsDiagonal
import Mathlib.Tactic.Ring

open Algebra TensorProduct TrivSqZeroExt GLCJet.SecondDiagonal
namespace GLCJet.TaylorSquare
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 165000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2048

variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]

def boxResidue : Box A →ₐ[k] A := (fstHom k A A).comp (fstHom k (Dual A) (Dual A))

def Xstep : Box A := ⟨⟨0,1⟩,0⟩
def Ystep : Box A := ⟨0,1⟩

theorem Xstep_square : Xstep A * Xstep A = 0 := by
  apply TrivSqZeroExt.ext
  · apply TrivSqZeroExt.ext <;> simp [Xstep, fst_mul, snd_mul, op_smul_eq_smul, smul_eq_mul]
  · simp [Xstep, fst_mul, snd_mul, op_smul_eq_smul, smul_eq_mul]

theorem Ystep_square : Ystep A * Ystep A = 0 := by
  apply TrivSqZeroExt.ext <;> simp [Ystep, fst_mul, snd_mul, op_smul_eq_smul, smul_eq_mul]

theorem triple_zero (a b c d e f : Box A) :
    (a * Xstep A + b * Ystep A) * (c * Xstep A + d * Ystep A) *
      (e * Xstep A + f * Ystep A) = 0 := by
  calc
    _ = Xstep A * Xstep A *
        (a*c*e*Xstep A + (a*c*f + a*d*e + b*c*e)*Ystep A) +
        Ystep A * Ystep A *
        ((a*d*f + b*c*f + b*d*e)*Xstep A + b*d*f*Ystep A) := by ring
    _ = 0 := by rw [Xstep_square, Ystep_square, zero_mul, zero_mul, add_zero]

def nilIdeal : Ideal (Box A) := RingHom.ker (boxResidue k A).toRingHom

theorem nil_decompose (z : Box A) (hz : z ∈ nilIdeal k A) :
    ∃ a b : Box A, z = a * Xstep A + b * Ystep A := by
  have h : z.fst.fst = 0 := hz
  refine ⟨⟨⟨z.fst.snd,0⟩,0⟩, ⟨z.snd,0⟩, ?_⟩
  apply TrivSqZeroExt.ext
  · apply TrivSqZeroExt.ext <;>
      simp [h,Xstep,Ystep,fst_mul,snd_mul,op_smul_eq_smul,smul_eq_mul]
  · simp [Xstep,Ystep,fst_mul,snd_mul,op_smul_eq_smul,smul_eq_mul]

theorem nil_cube : nilIdeal k A ^ 3 ≤ ⊥ := by
  let N := nilIdeal k A
  change N ^ 3 ≤ ⊥
  rw [show N ^ 3 = (N * N) * N by rw [Submodule.pow_succ (n := 2),
    Submodule.pow_succ (n := 1), Submodule.pow_one]]
  apply Submodule.mul_le.mpr
  intro ab hab c hc
  refine Submodule.mul_induction_on (M := N) (N := N)
    (C := fun z => z*c ∈ (⊥ : Ideal (Box A))) hab ?_ ?_
  · intro a ha b hb
    obtain ⟨a₁,a₂,rfl⟩ := nil_decompose k A a ha
    obtain ⟨b₁,b₂,rfl⟩ := nil_decompose k A b hb
    obtain ⟨c₁,c₂,rfl⟩ := nil_decompose k A c hc
    exact Ideal.mem_bot.mpr (triple_zero A a₁ a₂ b₁ b₂ c₁ c₂)
  · intro a b ha hb
    rw [add_mul]
    exact add_mem ha hb

end
end GLCJet.TaylorSquare
