import GLCJetTaylorBoxIdeal

open TrivSqZeroExt GLCJet.TaylorSquare
namespace GLCJet.EtaleTensor.Test
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000

abbrev Rect := Box ℚ
def firstStep : Rect := Xstep ℚ
def secondStep : Rect := Ystep ℚ

/-- The positive square root of 1+h+k at source u=1 in the
two-independent-square-zero rectangle. -/
def liftedRoot : Rect := ⟨⟨1,1/2⟩,⟨1/2,-1/4⟩⟩

def firstRoot : Rect := ⟨⟨1,1/2⟩,0⟩

def mixedRead (z : Rect) : ℚ := z.snd.snd

theorem liftedRoot_square :
    liftedRoot * liftedRoot = 1 + firstStep + secondStep := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    norm_num [liftedRoot,firstStep,secondStep,Xstep,Ystep,fst_mul,snd_mul,
      fst_add,snd_add,op_smul_eq_smul,smul_eq_mul]

/-- At u=1 the quadratic term of exp(Δu) cancels that of the
square root, for the rank-one connection d+du. -/
def deltaRoot : Rect := liftedRoot - 1
def expLong : Rect := 1 + deltaRoot + (1/2:ℚ) • (deltaRoot*deltaRoot)
def expectedLong : Rect := ⟨⟨1,1/2⟩,⟨1/2,0⟩⟩
def correctSecondShort : Rect := 1 + (liftedRoot - firstRoot)
def wrongSecondShort : Rect := ⟨⟨1,0⟩,⟨1/2,0⟩⟩

theorem expLong_cancels : expLong = expectedLong := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    norm_num [expLong,deltaRoot,liftedRoot,expectedLong,fst_mul,snd_mul,fst_add,snd_add,
      fst_sub,snd_sub,fst_smul,snd_smul,op_smul_eq_smul,smul_eq_mul]

theorem correct_midpoint_exp_product : firstRoot * correctSecondShort = expLong := by
  rw [expLong_cancels]
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    norm_num [firstRoot,correctSecondShort,liftedRoot,expectedLong,fst_mul,snd_mul,
      fst_add,snd_add,fst_sub,snd_sub,op_smul_eq_smul,smul_eq_mul]

theorem wrong_midpoint_exp_mixed :
    mixedRead (firstRoot * wrongSecondShort - expLong) = 1/4 := by
  rw [expLong_cancels]
  norm_num [mixedRead,firstRoot,wrongSecondShort,expectedLong,fst_mul,snd_mul,
    fst_add,snd_add,fst_sub,snd_sub,op_smul_eq_smul,smul_eq_mul]

end
end GLCJet.EtaleTensor.Test
