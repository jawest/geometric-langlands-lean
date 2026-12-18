import GLCSpectralTelExact
import Mathlib.RingTheory.Localization.BaseChange

/-! # The tensor comparison and exact kernel for arbitrary modules -/

open CategoryTheory
open scoped Polynomial TensorProduct
open LaurentPolynomial
namespace GLCSpectral.Koszul.Telescope
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 180000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {i : ℤ}

open Finsupp TensorProduct

abbrev Change (k V : Type u) [Field k] [AddCommGroup V] [Module k[X] V] :=
  LP k ⊗[k[X]] V

section
variable (k V : Type u) [Field k] [AddCommGroup V] [Module k[X] V]

scoped instance changeScalars : Module k (Change k V) :=
  Module.compHom (Change k V) (algebraMap k (LP k))

scoped instance changeTower : IsScalarTower k (LP k) (Change k V) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

variable [Module k V] [IsScalarTower k k[X] V]

def leg (n : ℕ) : V →ₗ[k] Change k V where
  toFun v := (T (-(n:ℤ)) : LP k) ⊗ₜ[k[X]] v
  map_add' _ _ := tmul_add _ _ _
  map_smul' a v := by
    change (T (-(n:ℤ)) : LP k) ⊗ₜ[k[X]] (a • v) = (algebraMap k (LP k) a) • ((T (-(n:ℤ)) : LP k) ⊗ₜ[k[X]] v)
    rw [← IsScalarTower.algebraMap_smul k[X] a v, ← smul_tmul, Algebra.smul_def,
      algebraMap_eq_toLaurent, Polynomial.algebraMap_eq, Polynomial.toLaurent_C,C_eq_algebraMap, smul_tmul', smul_eq_mul]

def assemble {U : Type u} [AddCommGroup U] [Module k U] (f : ℕ → V →ₗ[k] U) : Stages V →ₗ[k] U := Finsupp.lsum k f

omit [Module k[X] V] [IsScalarTower k k[X] V] in
theorem assemble_single {U : Type u} [AddCommGroup U] [Module k U] (f : ℕ → V →ₗ[k] U) (n : ℕ) (v : V) :
    assemble k V f (single n v) = f n v := lsum_single k f n v

def evaluate : Stages V →ₗ[k] Change k V := assemble k V (leg k V)

theorem eval_single (n : ℕ) (v : V) :
    evaluate k V (single n v) = (T (-(n:ℤ)) : LP k) ⊗ₜ[k[X]] v :=
  assemble_single k V (leg k V) n v

theorem eval_surjective : Function.Surjective (evaluate k V) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨x+y,map_add _ _ _⟩
  | tmul p v =>
    refine induction_on_mul_T p ?_
    intro f n
    exact ⟨single n (f • v),by rw [eval_single,← smul_tmul,Algebra.smul_def,algebraMap_eq_toLaurent]⟩
end
variable [Module k[X] V] [IsScalarTower k k[X] V]
  (C : Data k V) (h : ∀ (p : k[X]) x, action C p x = p • x)

omit [IsScalarTower k k[X] V] in
include h in
theorem period_act (x : V) : C.T x = (Polynomial.X : k[X]) • x := by rw [← action_X, h]

include h in
theorem eval_gap (z : Stages V) : evaluate k V (gap C z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | single n x =>
    rw [gap_single,map_sub,eval_single,eval_single,period_act C h,← smul_tmul,
      Algebra.smul_def,algebraMap_eq_toLaurent,Polynomial.toLaurent_X,← T_add,
      show 1 + -((n+1:ℕ):ℤ) = -(n:ℤ) by omega,sub_self]

include h in
theorem eval_exact (x : Stages V) (hx : evaluate k V x = 0) : ∃ z, gap C z = x := by
  refine relation_exact C _ (eval_gap C h) ?_ x hx
  intro n v e
  have a := congrArg (fun z : Change k V => (T (n:ℤ) : LP k) • z) e
  simp only [eval_single,smul_tmul',smul_eq_mul,← T_add,add_neg_cancel,T_zero,smul_zero] at a
  obtain ⟨⟨p,m,rfl⟩,hp⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers (Polynomial.X : k[X]))
    (TensorProduct.mk k[X] (LP k) V 1) (m := v)).mp a
  have b := h (Polynomial.X ^ m) v
  rw [map_pow,action_X] at b
  exact ⟨m,b.trans hp⟩

end
end GLCSpectral.Koszul.Telescope
