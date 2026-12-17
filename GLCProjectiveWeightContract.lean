import GLCProjectiveWeightLift

/-! Strong retraction onto diagonal constants and the logarithmic residue, including the normalization at the zero-chart origin. -/

namespace GLC1.ProjectiveLine.Weight
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

open Polynomial
open LaurentPolynomial (T invert)
variable (R : Type u) [CommRing R]
local notation "P" => (R[X] × R[X])
local notation "L" => LaurentPolynomial R

theorem detect {x y : P} (h : delta R x = delta R y) (e : anchor R x = anchor R y) :
    x = y := by
  change x.1.coeff 0 = y.1.coeff 0 at e
  have a (n : ℤ) : delta R x n = delta R y n := congrArg (fun z : L => z n) h
  apply Prod.ext <;> apply Polynomial.ext <;> intro i <;> cases i with
  | zero =>
    first | exact e | (have b := a 0
                       rw [delta_zero, delta_zero, e] at b
                       exact sub_left_inj.mp b)
  | succ i =>
    first | exact neg_injective ((delta_pos R x i).symm.trans
              ((a _).trans (delta_pos R y i)))
          | exact (delta_neg R x i).symm.trans ((a _).trans (delta_neg R y i))

theorem detect_forms : Function.Injective (forms R) := by
  intro x y h
  have a (n : ℤ) := congrArg (fun z : L => z n) h
  apply Prod.ext <;> apply Polynomial.ext <;> intro i
  · exact neg_injective ((forms_pos R x i).symm.trans ((a _).trans (forms_pos R y i)))
  · exact (forms_neg R x i).symm.trans ((a _).trans (forms_neg R y i))

def h₁ : Middle R →ₗ[R] P := (lift₀ R).comp (LinearMap.fst _ _ _)
def h₂ : L →ₗ[R] Middle R := (0 : L →ₗ[R] L).prod (lift₁ R)

theorem h₁_apply (x : Middle R) : h₁ R x = lift₀ R x.1 := rfl
theorem h₂_apply (x : L) : h₂ R x = (0, lift₁ R x) := rfl

theorem level₀ (x : P) : x = h₁ R (d₀ R x) + diagonal R (anchor R x) := by
  apply detect R
  · have e (c : R) : delta R (diagonal R c) = 0 := congrArg Prod.fst (diagonal_closed R c)
    rw [map_add, e, add_zero]
    exact (split₀ R _).1.symm
  · rw [map_add, h₁_apply, (split₀ R _).2, zero_add, anchor_diagonal]

theorem level₁ (x : Middle R) : x = h₂ R (d₁ R x) + d₀ R (h₁ R x) := by
  apply Prod.ext
  · change x.1 = 0 + delta R (lift₀ R x.1)
    rw [zero_add, (split₀ R x.1).1]
  · change x.2 = lift₁ R (d₁ R x) + grad R (lift₀ R x.1)
    apply detect_forms R
    rw [map_add, split₁, trace_boundary, map_zero, sub_zero, square, (split₀ R x.1).1,
      d₁_apply, sub_add_cancel]

theorem level₂ (x : L) : x = d₁ R (h₂ R x) + pole R (res R x) := by
  change x = forms R (lift₁ R x) - euler R 0 + _
  rw [map_zero, sub_zero, split₁, sub_add_cancel]

theorem side (x : Middle R) (y : L) (a : R) :
    anchor R (h₁ R x) = 0 ∧ h₁ R (h₂ R y) = 0 ∧ h₂ R (pole R a) = 0 := by
  refine ⟨(split₀ R x.1).2, map_zero (lift₀ R), Prod.ext rfl (detect_forms R ?_)⟩
  change forms R (lift₁ R (pole R a)) = forms R 0
  rw [split₁, res_pole, sub_self, map_zero]

theorem exact_middle : LinearMap.range (d₀ R) = LinearMap.ker (d₁ R) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (complex R x)
  · intro x hx
    have e := level₁ R x
    rw [LinearMap.mem_ker.mp hx, map_zero, zero_add] at e
    exact ⟨_, e.symm⟩

end
end GLC1.ProjectiveLine.Weight
