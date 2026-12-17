import GLCProjectiveRigidSplit

/-! The two nonzero homotopy components. The minus sign in δω − df is essential to the middle identity. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Rigid
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open Polynomial TwoChart DeRham Cech Sections
variable (k : Type u) [Field k]
local notation "δ₀" => sectionDifference k 0
local notation "δ₁" => sectionDifference k (-2)

def hOne : Middle k →ₗ[k] Pairs k := (liftFunction k).comp (LinearMap.fst _ _ _)
def hTwo : Intersection k →ₗ[k] Middle k :=
  (0 : Intersection k →ₗ[k] Intersection k).prod (liftForm k)

theorem trace_boundary (s : Middle k) : residue k (dOne k s) = 0 :=
  LinearMap.mem_ker.mp ((range_residue k) ▸ LinearMap.mem_range_self (dOne k) s)

theorem diagonal_difference (a : k) : δ₀ (diagonal k a) = 0 :=
  congrArg Prod.fst (diagonal_closed k a)

theorem level_zero (s : Pairs k) : s = hOne k (dZero k s) + diagonal k (atZero k s) := by
  have h : s - diagonal k (atZero k s) ∈ Based k :=
    LinearMap.mem_ker.mpr (by rw [map_sub, augment, sub_self])
  have e : normalized k ⟨_, h⟩ = δ₀ s := by
    change δ₀ (s - _) = _
    rw [map_sub, diagonal_difference, sub_zero]
  apply sub_eq_iff_eq_add.mp
  exact congrArg Subtype.val ((normalized k).eq_symm_apply.mpr e)

theorem level_one (s : Middle k) : s = hTwo k (dOne k s) + dZero k (hOne k s) := by
  apply Prod.ext
  · change s.1 = 0 + δ₀ (liftFunction k s.1)
    rw [zero_add, lift_function]
  · change s.2 = liftForm k (dOne k s) + chartD k (liftFunction k s.1)
    apply forms_injective k
    rw [map_add, lift_form, trace_boundary, map_zero, sub_zero, DeRham.square, lift_function,
      dOne_apply, sub_add_cancel]

theorem level_two (s : Intersection k) : s = dOne k (hTwo k s) + pole k (residue k s) := by
  change s = (δ₁ (liftForm k s) - overlapD k 0) + _
  rw [map_zero, sub_zero, lift_form, sub_add_cancel]

theorem side_conditions (x : Middle k) (y : Intersection k) (a : k) :
    atZero k (hOne k x) = 0 ∧ hOne k (hTwo k y) = 0 ∧ hTwo k (pole k a) = 0 := by
  refine ⟨lift_based k x.1, map_zero (liftFunction k), Prod.ext rfl (forms_injective k ?_)⟩
  change δ₁ (liftForm k (pole k a)) = δ₁ 0
  rw [lift_form, trace_pole, sub_self, map_zero]

end
end GLC1.ProjectiveLine.Rigid
