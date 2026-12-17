import GLCTorusWedge

/-! # Restricting the comparison to exterior powers -/

open ExteriorAlgebra KaehlerDifferential
set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLCTorusFrame
noncomputable section
universe u
variable (k : Type u) [Field k] {m n r p q : ℕ}

abbrev Piece (n p : ℕ) := ⋀[R k n]^p (Ω[R k n⁄k])

theorem degree_add {x y : Log k n} (hx : Degree k p x) (hy : Degree k p y) :
    Degree k p (x + y) :=
  fun w => Submodule.add_mem _ (hx w) (hy w)

theorem degree_mul {x y : Log k n} (hx : Degree k p x) (hy : Degree k q y) :
    Degree k (p+q) (x * y) := by
  refine degree_induction k (C := fun z => Degree k (p+q) (z * y)) x hx ?_ ?_ ?_
  · dsimp only; rw [zero_mul]; exact fun _ => Submodule.zero_mem _
  · intro a b ha hb
    rw [add_mul]
    exact degree_add k ha hb
  intro w v hv
  let a : Log k n := Finsupp.single w v
  refine degree_induction k (C := fun z => Degree k (p+q) (a * z)) y hy ?_ ?_ ?_
  · dsimp only; rw [mul_zero]; exact fun _ => Submodule.zero_mem _
  · intro u t hu ht
    rw [mul_add]
    exact degree_add k hu ht
  intro l b hb
  unfold a
  rw [AddMonoidAlgebra.single_mul_single]
  intro u
  change Finsupp.single (w+l) (v*b) u ∈ _
  by_cases h : w + l = u
  · subst u
    rw [Finsupp.single_eq_same, exteriorPower, pow_add]
    exact Submodule.mul_mem_mul hv hb
  · rw [Finsupp.single_eq_of_ne h]
    exact Submodule.zero_mem _

def logPiece (n p : ℕ) : Submodule (R k n) (Log k n) where
  carrier := {x | Degree k p x}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' := degree_add k
  smul_mem' a x hx := by
    rw [Algebra.smul_def, log_scalar]
    have h : Degree k 0 (scalars k a) := by rw [scalars_eq]; exact ofFunction_degree k a
    have e := degree_mul k h (show Degree k p x from hx)
    rw [zero_add] at e
    exact e

theorem encode_degree {x : Actual k n} (hx : x ∈ Piece k n p) :
    Degree k p (encode k x) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap a => rw [encode_function, scalars_eq]; exact ofFunction_degree k a
  | add x y _ _ _ h g => rw [map_add]; exact degree_add k h g
  | mem_mul m hm i x hx ih =>
    obtain ⟨ω, rfl⟩ := hm
    rw [map_mul]
    have h : Degree k 1 (encode k (ι (R k n) ω)) := by rw [encode_one]; exact ofOne_degree k ω
    rw [Nat.succ_eq_add_one, add_comm i]
    exact degree_mul k h ih

theorem fixed_degree {x : E k n} (hx : x ∈ ⋀[k]^p (Fin n → k)) :
    fixed k x ∈ Piece k n p := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap a =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k (R k n) (Actual k n),
      Piece, exteriorPower, pow_zero]
    exact Submodule.algebraMap_mem _
  | add x y _ _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | mem_mul m hm i x hx ih =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, fixed_ι, Piece, exteriorPower, pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) ih

theorem decode_degree {x : Log k n} (hx : Degree k p x) :
    decode k x ∈ Piece k n p := by
  refine degree_induction k (C := fun z => decode k z ∈ Piece k n p) x hx ?_ ?_ ?_
  · dsimp only; rw [map_zero]; exact Submodule.zero_mem _
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  intro w v hv
  rw [decode_single, ← Algebra.commutes, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (fixed_degree k hv)

def graded (n p : ℕ) : Piece k n p ≃ₗ[R k n] logPiece k n p :=
  LinearEquiv.ofSubmodules (comparison k).toLinearEquiv _ _ (by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact encode_degree k hy
    · intro h
      exact ⟨decode k x, decode_degree k h, encode_decode k x⟩)

theorem graded_apply (x : Piece k n p) : (graded k n p x).val = encode k x.val := rfl

end
end GLCTorusFrame
