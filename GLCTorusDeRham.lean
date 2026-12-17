import GLCTorusPull

/-! # Exterior differentiation on the actual Kähler algebra

Transport the finite Laurent differential. Check the graded derivation law,
the universal derivative on functions and naturality for all monomial maps.
-/

open ExteriorAlgebra KaehlerDifferential
set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLCTorusFrame
noncomputable section
universe u
variable (k : Type u) [Field k] {m n r p q : ℕ}

def logD : Log k n →ₗ[k] Log k n := d k

theorem logD_single (w : W n) (v : E k n) :
    logD k (Finsupp.single w v) = Finsupp.single w (wedgeD k w v) := by
  apply Finsupp.ext
  intro u
  change wedgeD k u (Finsupp.single w v u) = _
  by_cases h : w = u
  · subst u; rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h, map_zero]

theorem logD_pull (f : W m →+ W n) (x : Log k m) :
    logD k (logPull k f x) = logPull k f (logD k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ a b => rw [map_add, map_add, map_add, map_add, a, b]
  | single w v =>
    rw [logPull_single, logD_single, logD_single, logPull_single, wedgeD_apply, wedgeD_apply,
      map_mul, wedgePull, map_apply_ι, cotangent_symbol]

theorem logD_leibniz {x : Log k n} (hx : Degree k p x) (y : Log k n) :
    logD k (x * y) = logD k x * y + (-1 : k)^p • (x * logD k y) := by
  refine degree_induction k (C := fun z =>
    logD k (z * y) = logD k z * y + (-1 : k)^p • (z * logD k y)) x hx (by simp) ?_ ?_
  · intro a b ha hb
    rw [add_mul, map_add, ha, hb, map_add, add_mul, add_mul, smul_add, add_add_add_comm]
  intro w v hv
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [mul_add, map_add, ha, hb, map_add, mul_add, mul_add, smul_add, add_add_add_comm]
  | single u b =>
    rw [AddMonoidAlgebra.single_mul_single, logD_single, logD_single, logD_single,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      wedgeD_leibniz k w u hv, Finsupp.single_add, Finsupp.smul_single]

def exteriorD : Actual k n →ₗ[k] Actual k n :=
  (decode k).toLinearMap.comp ((logD k).comp (encodeK k).toLinearMap)

theorem exteriorD_apply (x : Actual k n) :
    exteriorD k x = decode k (logD k (encode k x)) := rfl

theorem encode_D (x : Actual k n) : encode k (exteriorD k x) = logD k (encode k x) :=
  encode_decode k _

theorem exteriorD_sq (x : Actual k n) : exteriorD k (exteriorD k x) = 0 := by
  rw [exteriorD_apply, encode_D, show logD k (logD k (encode k x)) = 0 from d_sq k _, map_zero]

theorem exteriorD_degree {x : Actual k n} (hx : x ∈ Piece k n p) :
    exteriorD k x ∈ Piece k n (p+1) :=
  decode_degree k (d_degree k (encode_degree k hx))

theorem exteriorD_leibniz {x : Actual k n} (hx : x ∈ Piece k n p) (y : Actual k n) :
    exteriorD k (x * y) = exteriorD k x * y + (-1 : k)^p • (x * exteriorD k y) := by
  rw [exteriorD_apply, map_mul, logD_leibniz k (encode_degree k hx),
    map_add, map_smul, map_mul, map_mul, decode_encode, decode_encode]
  rfl

theorem exteriorD_function (a : R k n) :
    exteriorD k (algebraMap (R k n) (Actual k n) a) = ι (R k n) (D k (R k n) a) := by
  apply Function.LeftInverse.injective (decode_encode k)
  rw [encode_D, encode_function, scalars_eq, encode_one]
  exact d_function k a

theorem exteriorD_exact (a : R k n) :
    exteriorD k (ι (R k n) (D k (R k n) a)) = 0 := by
  rw [← exteriorD_function, exteriorD_sq]

theorem exteriorD_pull (f : W m →+ W n) (x : Actual k m) :
    exteriorD k (actualPull k f x) = actualPull k f (exteriorD k x) := by
  rw [exteriorD_apply, encode_natural, logD_pull, actualPull_apply, encode_D]

theorem exteriorD_fixed (v : E k n) : exteriorD k (fixed k v) = 0 := by
  rw [exteriorD_apply, encode_fixed,
    show logD k (Finsupp.single (0 : W n) v) = 0 from d_constant k v, map_zero]

theorem exteriorD_dlog (w : W n) : exteriorD k (ι (R k n) (logWeight k w)) = 0 := by
  rw [← fixed_symbol, ← fixed_ι, exteriorD_fixed]

theorem exteriorD_monomial (w : W n) (v : E k n) :
    exteriorD k (algebraMap (R k n) (Actual k n) (χ k w) * fixed k v) =
      algebraMap (R k n) (Actual k n) (χ k w) * fixed k (ι k (symbol k w) * v) := by
  rw [Algebra.commutes, Algebra.commutes (χ k w) (fixed k _),
    ← decode_single, ← decode_single, exteriorD_apply, encode_decode, logD_single]
  rfl

end
end GLCTorusFrame
