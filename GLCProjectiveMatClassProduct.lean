import GLCProjectiveMatCohomology

/-! The transported multiplication agrees with the actual product on cycles. The strict kernel has zero induced product. -/

namespace GLC1.ProjectiveLine.MatCup
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

open TwoChart Forms Cech DeRham Sections
variable (k : Type u) [Field k]
local notation "H" => TrivSqZeroExt k k
local notation "C" => Cup.Cochains k

variable (b : Bool)

def cyclesMul (x y : Cycles k b) : Cycles k b := by
  have e : star k x.val.val y.val.val ∈ source k b := by
    apply (source_iff k b _).mpr
    intro hb
    rw [eval_mul, (source_iff k b _).mp x.val.property hb, zero_mul]
  refine ⟨⟨_, e⟩, LinearMap.mem_ker.mpr (Subtype.ext ?_)⟩
  change d k (star k x.val.val y.val.val) = 0
  rw [leibniz, cycle_eq, cycle_eq]
  change product k 0 _ + product k _ 0 = 0
  rw [map_zero, LinearMap.zero_apply, map_zero, add_zero]

theorem cycle_product (x y : Cycles k b) :
    coeff k (star k x.val.val y.val.val) = coeff k x.val.val * coeff k y.val.val := by
  have h (i t j : Fin 2) :
      Cup.coeff k (Cup.cup k (x.val.val i t) (y.val.val t j)) =
      Cup.coeff k (x.val.val i t) * Cup.coeff k (y.val.val t j) :=
    Cup.coeff_product k (component k b x i t) (component k b y t j)
  apply Matrix.ext
  intro i j
  rw [coeff_entry, entry, map_add, h, h, Matrix.mul_apply, Fin.sum_univ_two]
  rfl

def targetMul (x y : target k b) : target k b :=
  ⟨x.val * y.val, (target_iff k b _).mpr fun h => by
    rw [origin_mul, (target_iff k b _).mp x.property h, zero_mul]⟩

def times (x y : Cohomology k b) : Cohomology k b :=
  (classify k b).symm (targetMul k b (classify k b x) (classify k b y))

theorem times_mk (x y : Cycles k b) :
    times k b (classOf k b x) (classOf k b y) = classOf k b (cyclesMul k b x y) :=
  (classify k b).injective (((classify k b).apply_symm_apply
    (targetMul k b (classify k b (classOf k b x)) (classify k b (classOf k b y)))).trans
      (Subtype.ext (cycle_product k b x y).symm))

theorem framed_mul_zero (x y : Cohomology k true) : times k true x y = 0 := by
  have zeroMul (a c : target k true) : targetMul k true a c = 0 := by
    have h (u : target k true) := pure k u.val ((target_iff k true _).mp u.property rfl)
    apply Subtype.ext
    change a.val * c.val = 0
    rw [← h a, ← h c, poles_mul]
  exact (congrArg (classify k true).symm
    (zeroMul (classify k true x) (classify k true y))).trans (map_zero (classify k true).symm)

end
end GLC1.ProjectiveLine.MatCup
