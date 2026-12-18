import GLCSpectralPeriodicFree
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Cochain complexes with a strict polynomial action in degree two -/

open CategoryTheory DualNumber
namespace GLCSpectral.Koszul
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {M N : DG k} {i : ℤ}

/-- The ambient space holds arrays. Only the displayed homogeneous
subspaces are terms of the complex. The variable acts by T. -/
structure Data (k V : Type u) [Field k] [AddCommGroup V] [Module k V] where
  gr : ℤ → Submodule k V
  δ : Module.End k V
  T : Module.End k V
  up : ∀ i, ∀ x ∈ gr i, δ x ∈ gr (i+1)
  two : ∀ i, ∀ x ∈ gr i, T x ∈ gr (i+2)
  sq : ∀ x, δ (δ x) = 0
  commute : ∀ x, δ (T x) = T (δ x)

variable (C : Data k V) (B : Data k W)

def action : Polynomial k →ₐ[k] Module.End k V := Polynomial.aeval C.T

theorem action_X : action C Polynomial.X = C.T := Polynomial.aeval_X _

theorem intertwine (f : V →ₗ[k] W) (h : ∀ x, f (C.T x) = B.T (f x))
    (p : Polynomial k) (x : V) : f (action C p x) = action B p (f x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | monomial n a =>
    induction n with
    | zero =>
      rw [Polynomial.monomial_zero_left, action, action, Polynomial.aeval_C, Polynomial.aeval_C]
      exact map_smul f a x
    | succ n ih =>
      rw [show Polynomial.monomial (n+1) a = Polynomial.X * Polynomial.monomial n a by
        rw [← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_mul_monomial, one_mul,
          Nat.add_comm]]
      rw [map_mul, map_mul, action_X, action_X, Module.End.mul_apply, Module.End.mul_apply, h, ih]

theorem differential_linear (p : Polynomial k) (x : V) :
    C.δ (action C p x) = action C p (C.δ x) :=
  intertwine C C C.δ C.commute p x

abbrev term (i : ℤ) := ModuleCat.of k (C.gr i)

def differential (i : ℤ) : term C i ⟶ term C (i+1) :=
  ModuleCat.ofHom (C.δ.restrict (C.up i))

theorem square (i : ℤ) : differential C i ≫ differential C (i+1) = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (C.sq x.val))

def complex : CochainComplex (ModuleCat.{u} k) ℤ :=
  CochainComplex.of (term C) (differential C) (square C)

theorem complex_d (i : ℤ) : (complex C).d i (i+1) = differential C i :=
  CochainComplex.of_d _ _ _ _

structure Morph where
  f : V →ₗ[k] W
  degree : ∀ i, ∀ x ∈ C.gr i, f x ∈ B.gr i
  chain : ∀ x, f (C.δ x) = B.δ (f x)
  linear : ∀ x, f (C.T x) = B.T (f x)

variable {C B}

theorem polynomial_linear (F : Morph C B) (p : Polynomial k) (x : V) :
    F.f (action C p x) = action B p (F.f x) := intertwine C B F.f F.linear p x

def induced (F : Morph C B) : complex C ⟶ complex B :=
  CochainComplex.ofHom _ _ _ _ _ _ (fun i => ModuleCat.ofHom (F.f.restrict (F.degree i)))
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (F.chain x.val).symm))

end
end GLCSpectral.Koszul
