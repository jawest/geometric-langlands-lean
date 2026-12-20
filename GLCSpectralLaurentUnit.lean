import GLCSpectralExterior
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Exact
import Mathlib.RingTheory.TensorProduct.Basic

/-! The free cochain resolution of the unit of the one-dimensional torus.
Its tensor with the residue field is calculated as a graded algebra. -/

open DualNumber LaurentPolynomial TrivSqZeroExt
open scoped TensorProduct Polynomial
namespace GLCSpectral.LaurentUnit
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 130000
variable (k : Type u) [Field k]
local notation "A" => LaurentPolynomial k

def atOne : A →+* k := eval₂ (RingHom.id k) 1

@[simp] theorem atOne_T (n : ℤ) : atOne k (T n) = 1 := by
  simp [atOne, eval₂_T]

@[simp] theorem atOne_C (a : k) : atOne k (C a) = a := by
  simp [atOne, eval₂_C]

def boundary : A →ₗ[A] A := LinearMap.mulLeft A (T 1 - 1)

theorem regular : Function.Injective (boundary k) := by
  have hn : (T 1 : A) - 1 ≠ 0 := by
    intro h
    have e := congrArg (fun p : A => p 1) (sub_eq_zero.mp h)
    rw [← T_zero] at e
    simp only [T_apply,if_pos, if_neg (show (1 : ℤ) ≠ 0 by decide)] at e
    exact one_ne_zero e
  exact mul_right_injective₀ hn

theorem exact_unit : Function.Exact (boundary k) (atOne k) := by
  intro p
  constructor
  · induction p using LaurentPolynomial.induction_on_mul_T with
    | Qf =>
      rename_i f n
      intro h
      rw [map_mul,atOne_T,mul_one] at h
      have root : f.IsRoot 1 := by
        change f.eval 1 = 0
        simpa only [atOne, eval₂_toLaurent, Units.val_one, Polynomial.eval] using h
      obtain ⟨q,rfl⟩ := Polynomial.dvd_iff_isRoot.mpr root
      refine ⟨Polynomial.toLaurent q * T (-n), ?_⟩
      change ((T 1 : A) - 1) * _ = _
      simp only [map_mul,map_sub,map_one,Polynomial.toLaurent_X,mul_assoc]
  · rintro ⟨q,rfl⟩
    change atOne k ((T 1 - 1) * q) = 0
    simp

/-- In degrees 0 and −1 these are the two free terms, with exterior product. -/
def d : Module.End A (DualNumber A) :=
  (inlAlgHom A A A).toLinearMap.comp ((boundary k).comp (sndHom A A))

theorem d_apply (x : DualNumber A) : d k x = inl ((T 1 - 1) * x.snd) := rfl

theorem d_terms (a : A) :
    d k (inl a) = 0 ∧ d k (inr a) = inl (boundary k a) := by
  exact ⟨by simp [d_apply],rfl⟩

theorem d_squared (x : DualNumber A) : d k (d k x) = 0 := by simp [d_apply]

section Tensor
variable (R : Type u) [CommRing R] [Algebra R k]
def specialize : DualNumber R →ₐ[R] k[ε] :=
  DualNumber.lift ⟨(Algebra.ofId R k[ε], ε), eps_mul_eps,fun _ => commute_eps_left _⟩

def compare : k ⊗[R] DualNumber R →ₐ[k] k[ε] :=
  Algebra.TensorProduct.lift (Algebra.ofId k k[ε]) (specialize k R) (fun _ _ => mul_comm _ _)

theorem tensor_formula (a : k) (x : DualNumber R) :
    compare k R (a ⊗ₜ[R] x) =
      inl a * (inl (algebraMap R k x.fst) + inl (algebraMap R k x.snd) * ε) := rfl

theorem tensor_even (a : k) (b : R) :
    compare k R (a ⊗ₜ[R] inl b) = inl (a * algebraMap R k b) := by
  rw [tensor_formula, fst_inl, snd_inl, map_zero, inl_zero, zero_mul, add_zero, inl_mul_inl]

theorem tensor_gen : compare k R (1 ⊗ₜ[R] ε) = ε := by simp [tensor_formula]

def back : k[ε] →ₐ[k] k ⊗[R] DualNumber R :=
  DualNumber.lift ⟨(Algebra.ofId _ _, 1 ⊗ₜ[R] ε), by
    rw [Algebra.TensorProduct.tmul_mul_tmul, eps_mul_eps, TensorProduct.tmul_zero],
    fun a => (Algebra.commutes a (1 ⊗ₜ[R] (ε : DualNumber R) : k ⊗[R] DualNumber R)).symm⟩

theorem decompose {S : Type u} [CommRing S] (x : DualNumber S) :
    inl x.fst + inl x.snd * ε = x := by
  apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul]

theorem back_even (a : k) (b : R) :
    back k R (inl (a * algebraMap R k b)) = a ⊗ₜ[R] inl b := by
  rw [back, DualNumber.lift_apply_inl]
  change (a * algebraMap R k b) ⊗ₜ[R] (1 : DualNumber R) = _
  rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  rfl

def exterior : k ⊗[R] DualNumber R ≃ₐ[k] k[ε] :=
  AlgEquiv.ofAlgHom (compare k R) (back k R) (by
    apply DualNumber.algHom_ext
    change compare k R (back k R ε) = ε
    rw [back, DualNumber.lift_apply_eps]
    exact tensor_gen k R)
    (by
      apply Algebra.TensorProduct.ext'
      intro a x
      change back k R (compare k R (a ⊗ₜ[R] x)) = a ⊗ₜ[R] x
      rw [tensor_formula, mul_add, ← mul_assoc, inl_mul_inl, inl_mul_inl,
        map_add, map_mul, back_even, back_even]
      rw [show back k R ε = 1 ⊗ₜ[R] ε by simp [back], Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, ← TensorProduct.tmul_add, decompose])
end Tensor

/-- Graded Leibniz on the two free terms. -/
theorem leibniz (a : A) (x : DualNumber A) :
    d k (inl a * x) = inl a * d k x ∧
    d k (inr a * x) = d k (inr a) * x - inr a * d k x := by
  constructor <;> apply TrivSqZeroExt.ext <;>
    simp [d_apply, mul_assoc, mul_left_comm, mul_comm]

/-- Extend a substitution f by sending the odd basis element to v ε. -/
def liftOdd {R : Type u} [CommRing R] (f : R →+* R) (v : R) :
    DualNumber R →+* DualNumber R where
  toFun x := (f x.fst, v * f x.snd)
  map_zero' := by apply TrivSqZeroExt.ext <;> simp [fst,snd]
  map_one' := TrivSqZeroExt.ext (map_one f) (show v * f 0 = 0 by simp)
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add f x.fst y.fst
    · change v * f (x.snd + y.snd) = v * f x.snd + v * f y.snd
      rw [map_add,mul_add]
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · change f (x*y).fst = f x.fst * f y.fst
      simp
    · rw [DualNumber.snd_mul]
      change v * f (x*y).snd = f x.fst * (v * f y.snd) + v * f x.snd * f y.fst
      rw [DualNumber.snd_mul,map_add,map_mul,map_mul,mul_add,mul_left_comm v, mul_assoc]

/-- The factor relating the substituted equation to z−1 gives a chain lift. -/
structure Lift where
  sub : A →+* A
  factor : A
  preserves (x : A) : atOne k (sub x) = atOne k x
  relation : sub (T 1 - 1) = (T 1 - 1) * factor

theorem chain (F : Lift k) (x : DualNumber A) :
    d k (liftOdd F.sub F.factor x) = liftOdd F.sub F.factor (d k x) := by
  apply TrivSqZeroExt.ext
  · change (T 1 - 1 : A) * (F.factor * F.sub x.snd) = F.sub ((T 1 - 1) * x.snd)
    rw [map_mul, F.relation, mul_assoc]
  · change (0 : A) = F.factor * F.sub 0
    rw [map_zero,mul_zero]

def square : Lift k where
  sub := eval₂ C (isUnit_T 2).unit
  factor := T 1 + 1
  preserves x := by
    induction x using LaurentPolynomial.induction_on' with
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
    | C_mul_T n a =>
      rw [map_mul,eval₂_C,eval₂_T,map_mul,map_mul,atOne_T]
      have e : Units.map (atOne k).toMonoidHom (isUnit_T 2).unit = 1 :=
        Units.ext (atOne_T k 2)
      let u : Aˣ := (isUnit_T 2).unit
      rw [show atOne k ↑(u ^ n) = 1 from
        congrArg (fun w : kˣ => w.val) ((map_zpow (Units.map (atOne k).toMonoidHom)
          (isUnit_T 2).unit n).trans (show _ = (1 : kˣ) by rw [e,one_zpow]))]
  relation := by
    rw [map_sub, map_one, eval₂_T, zpow_one, IsUnit.unit_spec,
      sub_mul, one_mul, mul_add, mul_one, add_comm (T (1 : ℤ) : A) 1, add_sub_add_right_eq_sub]
    rw [← T_add]
    norm_num

def inverse : Lift k where
  sub := invert.toAlgHom.toRingHom
  factor := -T (-1)
  preserves x := by
    change atOne k (invert x) = _
    induction x using LaurentPolynomial.induction_on' with
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
    | C_mul_T n a => simp
  relation := by
    change invert ((T 1 : A) - 1) = _
    rw [map_sub, invert_T, map_one, mul_neg, sub_mul, one_mul, ← T_add,
      add_neg_cancel, T_zero, neg_sub]

theorem liftOdd_fst {R : Type u} [CommRing R] (f : R →+* R) (v : R) (x : DualNumber R) :
    (liftOdd f v x).fst = f x.fst := rfl

theorem liftOdd_snd {R : Type u} [CommRing R] (f : R →+* R) (v : R) (x : DualNumber R) :
    (liftOdd f v x).snd = v * f x.snd := rfl

theorem substitute (F : Lift k) (a : A) (x : DualNumber A) :
    liftOdd F.sub F.factor (a • x) = F.sub a • liftOdd F.sub F.factor x := by
  apply TrivSqZeroExt.ext <;>
    simp [liftOdd_fst, liftOdd_snd, mul_left_comm, mul_comm, mul_assoc]

theorem baseChange_mul_zero (R : Type u) [CommRing R] [Algebra R k] (r : R) (h : algebraMap R k r = 0) :
    LinearMap.baseChange k (LinearMap.mulLeft R r) = 0 := by
  apply LinearMap.ext
  intro y
  induction y using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, LinearMap.zero_apply]
    change a ⊗ₜ[R] (r • x) = 0
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, h, zero_mul,TensorProduct.zero_tmul]

/-- Only here do we use the residue module structure, via z ↦ 1. -/
local instance (priority := 5) residue : Algebra A k := (atOne k).toAlgebra
-- Use multiplication on A itself, to keep it distinct from the coefficientwise residue action.
attribute [local instance high] Semiring.toModule

theorem resolution :
    Module.Free A A ∧ Function.Injective (boundary k) ∧
    Function.Exact (boundary k) (Algebra.linearMap A k) ∧
    Function.Surjective (Algebra.linearMap A k) :=
  ⟨inferInstance,regular k,exact_unit k,fun a => ⟨C a, atOne_C k a⟩⟩

theorem arrow_zero : LinearMap.baseChange k (boundary k) = 0 := by
  apply baseChange_mul_zero k A (T 1 - 1)
  change atOne k (T 1 - 1) = 0
  simp

/-- Ordinary tensor applied to the differential of the free resolution. -/
theorem zero_after_tensor : LinearMap.baseChange k (d k) = 0 := by
  apply LinearMap.ext
  intro y
  induction y using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a x =>
    apply (exterior k A).injective
    rw [LinearMap.baseChange_tmul, LinearMap.zero_apply, map_zero, d_apply]
    change compare k A (a ⊗ₜ[A] inl (((T 1 : A) - 1) * x.snd)) = (0 : k[ε])
    rw [tensor_even]
    change inl (a * atOne k ((T 1 - 1) * x.snd)) = (0 : k[ε])
    simp

def odd : k ⊗[A] DualNumber A := 1 ⊗ₜ[A] ε

theorem generator :
    exterior k A (odd k) = ε ∧ exterior k A (odd k) ∈ part k (-1) ∧
    odd k ≠ 0 ∧ odd k * odd k = 0 := by
  have h : exterior k A (odd k) = ε := tensor_gen k A
  refine ⟨h, h.symm ▸ (generators k).2.1, ?_, ?_⟩
  · intro e
    exact (generators k).2.2.1 (h.symm.trans (by rw [e,map_zero]))
  · apply (exterior k A).injective
    rw [map_mul, h, eps_mul_eps, map_zero]

def carried (F : Lift k) : k[ε] →+* k[ε] :=
  liftOdd (RingHom.id k) (atOne k F.factor)

theorem pure (a : k) (x : DualNumber A) :
    (exterior k A (a ⊗ₜ[A] x)).fst = a * atOne k x.fst ∧
    (exterior k A (a ⊗ₜ[A] x)).snd = a * atOne k x.snd := by
  change (compare k A (a ⊗ₜ[A] x)).fst = _ ∧ (compare k A (a ⊗ₜ[A] x)).snd = _
  rw [tensor_formula]
  change (inl a * (inl (atOne k x.fst) + inl (atOne k x.snd) * ε) : k[ε]).fst = _ ∧
    (inl a * (inl (atOne k x.fst) + inl (atOne k x.snd) * ε) : k[ε]).snd = _
  simp

/-- This is descent along the pure tensor map for the semilinear substitution,
including its action on the resolution generator. -/
theorem induced (F : Lift k) (a : k) (x : DualNumber A) :
    carried k F (exterior k A (a ⊗ₜ[A] x)) =
      exterior k A (a ⊗ₜ[A] liftOdd F.sub F.factor x) := by
  apply TrivSqZeroExt.ext
  · rw [carried,liftOdd_fst,RingHom.id_apply,(pure k _ _).1,(pure k _ _).1,
        liftOdd_fst,F.preserves]
  · rw [carried,liftOdd_snd,RingHom.id_apply,(pure k _ _).2,(pure k _ _).2,
        liftOdd_snd,map_mul,F.preserves,mul_left_comm]

theorem graded (a : k) (b : A) :
    exterior k A (a ⊗ₜ[A] inl b) ∈ part k 0 ∧
    exterior k A (a ⊗ₜ[A] inr b) ∈ part k (-1) := by
  refine ⟨⟨by simp, fun _ => ?_⟩,⟨fun _ => ?_, by simp⟩⟩
  · rw [(pure k _ _).2, snd_inl, map_zero, mul_zero]
  · rw [(pure k _ _).1, fst_inr, map_zero, mul_zero]

theorem intertwines (y : k ⊗[A] DualNumber A) :
    exterior k A ((LinearMap.baseChange k (d k)) y) = dA k (exterior k A y) := by
  rw [zero_after_tensor, LinearMap.zero_apply,map_zero]
  rfl

theorem substitutions :
    (square k).sub (T 1) = (T 1)^2 ∧ (inverse k).sub (T 1) = T (-1) := by
  refine ⟨?_,invert_T _⟩
  change eval₂ C (isUnit_T 2).unit (T 1 : A) = _
  rw [eval₂_T,zpow_one,IsUnit.unit_spec,T_pow]
  norm_num

theorem multiplier (F : Lift k) :
    carried k F ε = atOne k F.factor • (ε : k[ε]) := by
  apply TrivSqZeroExt.ext <;> simp [carried,liftOdd_fst,liftOdd_snd]

theorem signs :
    carried k (square k) ε = (2 : k) • (ε : k[ε]) ∧
    carried k (inverse k) ε = -(ε : k[ε]) := by
  rw [multiplier,multiplier]
  change atOne k (T 1 + 1) • (ε : k[ε]) = _ ∧ atOne k (-T (-1)) • (ε : k[ε]) = _
  simp [one_add_one_eq_two]

theorem lifted_signs :
    exterior k A (1 ⊗ₜ[A] liftOdd (square k).sub (square k).factor ε) = (2 : k) • (ε : k[ε]) ∧
    exterior k A (1 ⊗ₜ[A] liftOdd (inverse k).sub (inverse k).factor ε) = -(ε : k[ε]) := by
  rw [← induced, ← induced, show exterior k A (1 ⊗ₜ[A] ε) = ε from (generator k).1]
  exact signs k

end
end GLCSpectral.LaurentUnit
