import GLCSpencerNormal

/-! Spencer division, its remainder and compatibility with restriction. -/

namespace GLCSpencer
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

open GLCLaurent LaurentPolynomial
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "L" => LaurentPolynomial k
local notation "A" => GLCPolynomialWeyl.finiteOrder k
local notation "B" => GLCLaurent.finiteOrder k

def evalP : A →ₗ[A] P := LinearMap.toSpanSingleton A P 1
def evalL : B →ₗ[B] L := LinearMap.toSpanSingleton B L 1

theorem evalP_apply (F : A) : evalP k F = F.val 1 := rfl
theorem evalL_apply (F : B) : evalL k F = F.val 1 := rfl

theorem eval_mulP (p : P) : evalP k (mulP k p) = p := mul_one p
theorem eval_mulL (p : L) : evalL k (mulL k p) = p := mul_one p

theorem coefficient_zero (F : B) : coefficient k F.val 0 = evalL k F := by
  rw [coefficient,moment_zero,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul]
  rfl

variable [CharZero k]

theorem eval_restrict (F : A) :
    evalL k (restrict k F) = (evalP k F).toLaurent := by
  simpa only [map_one,evalL_apply,evalP_apply] using restrict_apply k F 1

/-- A left coefficient in front of each positive derivative power.
The remainder is the function obtained by applying the operator to one. -/
theorem divide (F : B) :
    ∃ n, F = ordered k n (fun j => coefficient k F.val (j+1)) * dL k +
      mulL k (evalL k F) := by
  obtain ⟨n,h⟩ := F.property
  have e : ordered k (n+1) (coefficient k F.val) = F :=
    Subtype.ext ((ordered_val k _ _).trans (normal_form k
      (order_mono k (Nat.le_succ n) h)))
  rw [ordered_step,coefficient_zero] at e
  exact ⟨n,e.symm⟩

def tailP (F : A) (n : ℕ) : A :=
  ∑ j ∈ Finset.range (n+1),
    mulP k ((((j+1).factorial : k)⁻¹) • GLCPolynomialWeyl.moment k (j+1) F.val) * dP k ^ j

theorem restrict_tail (F : A) (n : ℕ) :
    restrict k (tailP k F n) =
      ordered k n (fun j => coefficient k (restrict k F).val (j+1)) := by
  simp only [tailP,ordered,map_sum,map_mul,map_pow,restrict_mul,restrict_d,coefficient_restrict]

theorem divide_chart (F : A) :
    ∃ G : A, F = G * dP k + mulP k (evalP k F) := by
  obtain ⟨n,h⟩ := divide k (restrict k F)
  refine ⟨tailP k F n,restrict_injective k ?_⟩
  rw [map_add,map_mul,restrict_d,restrict_tail,restrict_mul,← eval_restrict]
  exact h

theorem injective_P : Function.Injective (fun F : A => F * dP k) := by
  intro F G e
  apply restrict_injective k
  apply injective_L k
  change restrict k F * dL k = restrict k G * dL k
  rw [← restrict_d,← map_mul,← map_mul,show F * dP k = G * dP k from e]

end
end GLCSpencer
