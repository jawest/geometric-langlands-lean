import GLCTorusUnprojected
import GLCTorusDescent

/-! # A nonzero normalized coboundary from the function X − 1 -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCTorusAW
noncomputable section
universe u
open GLCTorusFrame GLCTorusTotal GLCFoundations
variable (k : Type u) [Field k] {m n p q r s t : ℕ}

open ExteriorAlgebra

def testFunction : Piece k 1 0 :=
  ⟨algebraMap (R k 1) (Actual k 1) (χ k (axis 0) - 1), by
    rw [Piece, exteriorPower, pow_zero]
    exact Submodule.algebraMap_mem _⟩

theorem normalized_test (i : Fin 1) :
    act k (SimplexCategory.σ i) (testFunction k).val = 0 := by
  have e : i = 0 := Subsingleton.elim _ _
  subst i
  change actualPull k _ (algebraMap (R k 1) (Actual k 1) (χ k (axis 0) - 1)) = 0
  rw [actualPull_function, map_sub, map_one]
  erw [unit_coordinate k (0 : Fin 1), sub_self, map_zero]

theorem test_derivative : exteriorD k (testFunction k).val ≠ 0 := by
  intro h
  change exteriorD k (algebraMap (R k 1) (Actual k 1) (χ k (axis 0) - 1)) = 0 at h
  rw [exteriorD_function, ι_eq_zero_iff] at h
  have a := congrArg (fun v => coords k v 0) h
  dsimp only at a
  rw [coords_D, map_sub, euler_χ, Derivation.map_one_eq_zero, sub_zero, map_zero] at a
  have e : proj (0 : Fin 1) (axis 0) = 1 := by change axis (0 : Fin 1) 0 = 1; simp [axis]
  rw [e, Int.cast_one, one_smul] at a
  have b := congrArg (fun v : R k 1 => v (axis 0)) a
  change Finsupp.single (axis (0 : Fin 1)) (1:k) (axis 0) = 0 at b
  simp at b

def testInput : Arr k := shrink k (point 1 0 (testFunction k))

theorem testInput_on : On 1 (testInput k) := on_along _ (point_on _ rfl)

theorem testInput_expand : expand k (testInput k) = point 1 0 (testFunction k) := by
  apply expand_shrink_point
  intro i f hf
  rw [SimplexCategory.mono_iff_injective] at hf
  obtain ⟨j,z,rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective f hf
  rw [← act_comp, normalized_test, map_zero]

theorem nonzero_boundary : D (L k) (testInput k) ≠ 0 := by
  intro h
  have e : D (U k) (expand k (testInput k)) = 0 := by
    rw [expand, along_D, h, map_zero]
  rw [testInput_expand, D_point] at e
  have b := congrArg (fun v => v 1 1) e
  dsimp only [Pi.add_apply, Pi.zero_apply] at b
  rw [point_ne _ (Or.inl (by decide)), zero_add, point_eq] at b
  have a : (Vdiff k (testFunction k)).val = 0 := congrArg Subtype.val b
  rw [Vdiff_val, pow_one, neg_one_zsmul, neg_eq_zero] at a
  exact test_derivative k a

end
end GLCTorusAW
