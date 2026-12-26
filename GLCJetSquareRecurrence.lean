import GLCJetDiagonalRecurrence

/-! The actual square-chart direction, in every coefficient degree. -/
open Finset
namespace GLCJet.SquareChart.Direction
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1100

def coef : ℕ → B → B
  | 0 => id
  | n+1 => fun a => algebraMap ℚ B (1 / ((n:ℚ)+1)) * partialX (coef n a)

theorem coef_step (n : ℕ) (a : B) : partialX (coef n a) = (n+1) • coef (n+1) a := by
  have h : (n:ℚ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [coef,nsmul_eq_mul,← mul_assoc,← map_natCast (algebraMap ℚ B),← map_mul,
    Nat.cast_add,Nat.cast_one,mul_one_div_cancel h,map_one,one_mul]

theorem coef_add (a b : B) (n : ℕ) : coef n (a+b) = coef n a + coef n b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [coef]; simp only [ih,map_add,mul_add]

theorem coef_mul (a b : B) (n : ℕ) :
    (∑ p ∈ antidiagonal n, coef p.1 a * coef p.2 b) = coef n (a*b) := by
  refine Translation.convolution partialX.toLinearMap.toAddMonoidHom
    (fun i j => coef i a * coef j b) (fun i => coef i (a*b)) ?_ rfl
    (fun k => coef_step k _) n
  intro i j
  change partialX _ = _
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,coef_step,coef_step,
    mul_comm (coef j b),smul_mul_assoc,mul_smul_comm,add_comm]

variable {m : Type*} [Fintype m] [DecidableEq m]
local notation "M" => Matrix m m B

def along (U : M) : M →+ M where
  toFun V := V.map partialX + U * V
  map_zero' := by
    have e : (0:M).map partialX = 0 := Matrix.ext fun _ _ => map_zero partialX
    rw [e,mul_zero,add_zero]
  map_add' V W := by
    have e : (V+W).map partialX = V.map partialX + W.map partialX :=
      Matrix.ext fun _ _ => map_add partialX _ _
    rw [e,mul_add,add_add_add_comm]

theorem along_step (U : M) (n : ℕ) :
    along U (divided U n) = (n+1) • divided U (n+1) := by
  apply Matrix.ext
  intro i j
  have h : (n:ℚ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [divided,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,nsmul_eq_mul,← mul_assoc,
    ← map_natCast (algebraMap ℚ B),← map_mul,Nat.cast_add,Nat.cast_one,
    mul_one_div_cancel h,map_one,one_mul]
  rfl

omit [DecidableEq m] in
theorem along_product (U V W : M) :
    along U (V * W) = along U V * W + V * W.map partialX := by
  change (V * W).map partialX + U * (V * W) =
    (V.map partialX + U * V) * W + V * W.map partialX
  rw [deriv_product,add_mul,mul_assoc,add_right_comm]

/-- Ordered coefficient of s^i t^j in T(s) applied to the translated T(t). -/
theorem ordered (U : M) (i j : ℕ) :
    (∑ p ∈ antidiagonal i, divided U p.1 * (divided U j).map (coef p.2)) =
    (i+j).choose i • divided U (i+j) := by
  refine Translation.convolution (along U)
    (fun a b => divided U a * (divided U j).map (coef b))
    (fun n => (n+j).choose n • divided U (n+j)) ?_ ?_
    (fun n => Translation.translated_step _ _ (along_step U) n j) i
  · intro a b
    have e : ((divided U j).map (coef b)).map partialX =
        (b+1) • (divided U j).map (coef (b+1)) := Matrix.ext fun r c => coef_step b _
    rw [along_product,e,along_step,smul_mul_assoc,mul_smul_comm]
  · simp [divided,coef]

end
end GLCJet.SquareChart.Direction
