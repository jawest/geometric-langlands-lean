import GLCProjectiveCupModes

/-! The contraction gives an explicit primitive for the difference between a product of cycles and the product of their normal representatives. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cup
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open Polynomial TwoChart Forms Cech DeRham Sections
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "P" => (k[X] × k[X])
local notation "L" => LaurentPolynomial k
local notation "H" => TrivSqZeroExt k k

abbrev Cycles := LinearMap.ker (d k)

def represent (u : H) : Cycles k := ⟨includeModes k u, LinearMap.mem_ker.mpr (closed k u)⟩

def multiplyCycles (x y : Cycles k) : Cycles k :=
  ⟨cup k x.val y.val, LinearMap.mem_ker.mpr (by
    rw [leibniz, LinearMap.mem_ker.mp x.property, LinearMap.mem_ker.mp y.property,
      map_zero, LinearMap.zero_apply, map_zero, zero_add])⟩

def lower (x : Cochains k) : Cochains k :=
  (Rigid.hOne k x.2.1, Rigid.hTwo k x.2.2, 0)

theorem normalize (x : Cycles k) :
    x.val = d k (lower k x.val) + includeModes k (coeff k x.val) := by
  have h : d k x.val = 0 := LinearMap.mem_ker.mp x.property
  have a : dZero k x.val.1 = 0 := congrArg (fun z => z.2.1) h
  have b : dOne k x.val.2.1 = 0 := congrArg (fun z => z.2.2) h
  refine Prod.ext ?_ (Prod.ext ?_ (Rigid.level_two k _))
  · have e := Rigid.level_zero k x.val.1
    rw [a, map_zero] at e
    exact e
  · have e := Rigid.level_one k x.val.2.1
    rw [b, map_zero, zero_add] at e
    exact e.trans (add_zero _).symm

def correction (x y : Cycles k) : Cochains k :=
  cup k (lower k x.val) y.val + cup k (includeModes k (coeff k x.val)) (lower k y.val)

theorem normalize_product (x y : Cycles k) :
    (multiplyCycles k x y).val =
      d k (correction k x y) + includeModes k (coeff k x.val * coeff k y.val) := by
  have e (a : H) : parity k (includeModes k a) = includeModes k a :=
    Prod.ext rfl (Prod.ext neg_zero rfl)
  unfold correction
  rw [map_add, leibniz, leibniz, closed, LinearMap.mem_ker.mp y.property,
    map_zero, add_zero, map_zero, LinearMap.zero_apply, zero_add, e, include_mul,
    add_assoc, ← map_add, ← normalize k y, ← LinearMap.add_apply, ← map_add, ← normalize k x]
  rfl

theorem coeff_product (x y : Cycles k) :
    coeff k (multiplyCycles k x y).val = coeff k x.val * coeff k y.val := by
  rw [normalize_product, map_add, coeff_d, zero_add, coeff_include]

end
end GLC1.ProjectiveLine.Cup
