import GLCProjectiveCupProduct

/-! The finite direct sum of the actual three section modules. The differential uses DeRham.dZero and DeRham.dOne with no change of sign. -/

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

def d : Cochains k →ₗ[k] Cochains k where
  toFun x := (0, dZero k x.1, dOne k x.2.1)
  map_add' _ _ := Prod.ext (zero_add _).symm (Prod.ext (map_add _ _ _) (map_add _ _ _))
  map_smul' _ _ := Prod.ext (smul_zero _).symm (Prod.ext (map_smul _ _ _) (map_smul _ _ _))

def parity (x : Cochains k) : Cochains k := (x.1, -x.2.1, x.2.2)

theorem d_squared (x : Cochains k) : d k (d k x) = 0 :=
  Prod.ext rfl (Prod.ext (map_zero (dZero k)) (dOne_dZero k _))

theorem d_parity (x : Cochains k) : d k (parity k x) = -parity k (d k x) :=
  Prod.ext (neg_zero.symm) (Prod.ext (neg_neg _).symm (map_neg _ _))

theorem read_d (x : Cochains k) : read k (d k x) = differential k (read k x) := by
  refine Prod.ext (map_zero (charts k)) (Prod.ext
    (Prod.ext (read_functions k x.1) (read_grad k x.1)) ?_)
  change overlapCoordinate k (dOne k x.2.1) = _
  rw [dOne_apply, map_sub, read_forms, read_deriv]
  rfl

theorem read_parity (x : Cochains k) : read k (parity k x) = sign k (read k x) :=
  Prod.ext rfl (Prod.ext (map_neg ((overlapCoordinate k).prodCongr (charts k)) _) rfl)

def cup : Cochains k →ₗ[k] Cochains k →ₗ[k] Cochains k :=
  ((product k).compl₁₂ (read k).toLinearMap (read k).toLinearMap).compr₂
    (read k).symm.toLinearMap

theorem read_cup (x y : Cochains k) :
    read k (cup k x y) = multiply k (read k x) (read k y) :=
  (read k).apply_symm_apply _

theorem associative (x y z : Cochains k) :
    cup k (cup k x y) z = cup k x (cup k y z) := by
  apply (read k).injective
  simp only [read_cup, multiply_assoc]

theorem leibniz (x y : Cochains k) :
    d k (cup k x y) = cup k (d k x) y + cup k (parity k x) (d k y) := by
  apply (read k).injective
  simp only [map_add, read_d, read_cup, read_parity, signed_rule]

theorem augment_mul (x y : Cochains k) :
    Rigid.atZero k (cup k x y).1 = Rigid.atZero k x.1 * Rigid.atZero k y.1 := by
  have e : (charts k (cup k x y).1).1 = (charts k x.1).1 * (charts k y.1).1 :=
    congrArg (fun z => z.1.1) (read_cup k x y)
  change (charts k (cup k x y).1).1.coeff 0 = _
  rw [e]
  exact map_mul Polynomial.constantCoeff (charts k x.1).1 (charts k y.1).1

end
end GLC1.ProjectiveLine.Cup
