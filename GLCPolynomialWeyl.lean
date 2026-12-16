import GLCAmitsurConnection
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.RingQuot

/-!
# A polynomial connection as a module over the first Weyl algebra

We use the associative algebra on two generators with DX - XD = 1.
Multiplication of endomorphisms acts by composition, with the right
factor acting first. No characteristic assumption is required for
this presentation or for the resulting action.
-/

open GLCAmitsurConnection (Connection Horizontal descend recover_horizontal)
open GLCAmitsurCoaction (Datum invariants)
open GLCAmitsurEffective (recover)
open TensorProduct

namespace GLCPolynomialWeyl
noncomputable section
universe u v w z
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

inductive Generator
  | coord
  | diff

variable (k : Type u) [CommRing k]

/-- The relation generates a two-sided ring congruence via RingQuot. -/
inductive Relation : FreeAlgebra k Generator → FreeAlgebra k Generator → Prop
  | comm : Relation
      (FreeAlgebra.ι k .diff * FreeAlgebra.ι k .coord -
       FreeAlgebra.ι k .coord * FreeAlgebra.ι k .diff) 1

abbrev Weyl := RingQuot (Relation k)

def X : Weyl k := RingQuot.mkAlgHom k (Relation k) (FreeAlgebra.ι k .coord)
def D : Weyl k := RingQuot.mkAlgHom k (Relation k) (FreeAlgebra.ι k .diff)

theorem commutator : D k * X k - X k * D k = 1 := by
  have h := RingQuot.mkAlgHom_rel k (Relation.comm (k := k))
  simpa only [map_sub, map_mul, map_one, D, X] using h

section Universal
variable {R : Type v} [Ring R] [Algebra k R] (x d : R)
  (h : d * x - x * d = 1)

private def generators (x d : R) : Generator → R
  | .coord => x
  | .diff => d

include h in
/-- Every ordered pair with the specified commutator defines an action. -/
def lift : Weyl k →ₐ[k] R :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (generators x d), by
    intro a b r
    cases r
    simp only [map_sub, map_mul, map_one, FreeAlgebra.lift_ι_apply, generators, h]⟩

theorem lift_X : lift k x d h (X k) = x := by
  rw [lift, X, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

theorem lift_D : lift k x d h (D k) = d := by
  rw [lift, D, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

theorem hom_ext {f g : Weyl k →ₐ[k] R} (hx : f (X k) = g (X k)) (hd : f (D k) = g (D k)) :
    f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext t
  cases t
  · exact hx
  · exact hd

theorem lift_unique (f : Weyl k →ₐ[k] R) (hx : f (X k) = x) (hd : f (D k) = d) :
    f = lift k x d h :=
  hom_ext k (hx.trans (lift_X k x d h).symm) (hd.trans (lift_D k x d h).symm)

end Universal

/-- It suffices to treat scalars, the two generators, products and sums. -/
theorem induction (P : Weyl k → Prop)
    (scalar : ∀ c : k, P (algebraMap k (Weyl k) c))
    (coord : P (X k)) (diff : P (D k))
    (mul : ∀ a b, P a → P b → P (a * b)) (add : ∀ a b, P a → P b → P (a + b))
    (a : Weyl k) : P a := by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective k (Relation k) a
  induction w using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes]; exact scalar c
  | grade1 t => cases t; exact coord; exact diff
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

/-- Map polynomial expressions by substituting the coordinate generator. -/
def polynomial : Polynomial k →ₐ[k] Weyl k := Polynomial.aeval (X k)

variable {k} {M : Type v} [AddCommGroup M] [Module k M] [Module (Polynomial k) M]
  [IsScalarTower k (Polynomial k) M]
  (C : Connection (Polynomial.derivative' (R := k)) M)

def multiply : Polynomial k →ₐ[k] Module.End k M := Algebra.lsmul k k M

theorem leibniz_X (m : M) :
    C.op ((Polynomial.X : Polynomial k) • m) = m + (Polynomial.X : Polynomial k) • C.op m := by
  rw [C.leibniz, Polynomial.derivative'_apply, Polynomial.derivative_X, one_smul]

theorem connection_commutator :
    C.op * multiply Polynomial.X - multiply Polynomial.X * C.op = 1 := by
  refine LinearMap.ext fun m => ?_
  change C.op ((Polynomial.X : Polynomial k) • m) - (Polynomial.X : Polynomial k) • C.op m = m
  rw [leibniz_X, add_sub_cancel_right]

def representation : Weyl k →ₐ[k] Module.End k M :=
  lift k (multiply Polynomial.X) C.op (connection_commutator C)

theorem representation_X : representation C (X k) = multiply Polynomial.X :=
  lift_X k _ _ _

theorem representation_D : representation C (D k) = C.op := lift_D k _ _ _

theorem representation_unique (f : Weyl k →ₐ[k] Module.End k M)
    (hx : f (X k) = multiply Polynomial.X) (hd : f (D k) = C.op) :
    f = representation C := lift_unique k _ _ (connection_commutator C) f hx hd

theorem representation_polynomial :
    (representation C).comp (polynomial k) = multiply := by
  apply Polynomial.algHom_ext
  rw [AlgHom.comp_apply, polynomial, Polynomial.aeval_X, representation_X]

theorem polynomial_apply (p : Polynomial k) (m : M) :
    representation C (polynomial k p) m = p • m :=
  LinearMap.congr_fun (DFunLike.congr_fun (representation_polynomial C) p) m

/-- The module structure is local to the chosen operator. -/
def action : Module (Weyl k) M := Module.compHom M (representation C).toRingHom

theorem action_apply (a : Weyl k) (m : M) :
    letI := action C
    a • m = representation C a m := rfl

/-- The polynomial copy is faithful, as witnessed by the regular
polynomial connection evaluated at one. -/
theorem polynomial_injective (k : Type u) [CommRing k] : Function.Injective (polynomial k) := by
  intro p q hp
  let L := GLCAmitsurConnection.regular (Polynomial.derivative' (R := k))
  have he := LinearMap.congr_fun (congrArg (representation L) hp) (1 : Polynomial k)
  rw [polynomial_apply, polynomial_apply, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at he
  exact he

section Maps
variable {N : Type w} [AddCommGroup N] [Module k N] [Module (Polynomial k) N]
  [IsScalarTower k (Polynomial k) N]
  (C' : Connection (Polynomial.derivative' (R := k)) N)

/-- For polynomial-linear maps the extra condition for Weyl linearity
is exactly the square for the connection operator. -/
theorem equivariant_iff (f : M →ₗ[Polynomial k] N) :
    (∀ a : Weyl k, ∀ m, f (representation C a m) = representation C' a (f m)) ↔
      Function.Semiconj f C.op C'.op := by
  constructor
  · intro h m
    simpa only [representation_D] using h (D k) m
  · intro hf a
    refine induction k (fun b => ∀ m, f (representation C b m) =
      representation C' b (f m)) ?_ ?_ ?_ ?_ ?_ a
    · intro c m
      rw [AlgHom.commutes, AlgHom.commutes]
      exact f.map_smul_of_tower c m
    · intro m
      rw [representation_X, representation_X]
      exact f.map_smul Polynomial.X m
    · intro m
      rw [representation_D, representation_D]
      exact hf m
    · intro b c hb hc m
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hb, hc]
    · intro b c hb hc m
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hb, hc]

/-- Keep the underlying equivalence and strengthen its scalar ring. -/
def equivOfHorizontal (f : M ≃ₗ[Polynomial k] N) (hf : Function.Semiconj f C.op C'.op) :
    letI := action C
    letI := action C'
    M ≃ₗ[Weyl k] N := by
  letI := action C
  letI := action C'
  exact {
    toFun := f
    invFun := f.symm
    left_inv := f.symm_apply_apply
    right_inv := f.apply_symm_apply
    map_add' := map_add f
    map_smul' := (equivariant_iff C C' f.toLinearMap).mpr hf }

end Maps

section Base
variable {B : Type w} [CommRing B] [Algebra k B] [Algebra (Polynomial k) B]
  [IsScalarTower k (Polynomial k) B] [Module.Flat (Polynomial k) B]
  {ε : Derivation k B B}
  (h : ∀ p : Polynomial k, ε (algebraMap (Polynomial k) B p) =
    algebraMap (Polynomial k) B (Polynomial.derivative' p))
  {P : Type z} [AddCommGroup P] [Module k P] [Module (Polynomial k) P] [Module B P]
  [IsScalarTower k (Polynomial k) P] [IsScalarTower k B P] [IsScalarTower (Polynomial k) B P]
  (T : Datum (Polynomial k) B P) (L : Connection ε P) (H : Horizontal h T L)

local notation "I" => (invariants (Polynomial k) B P T)
local notation "E" => GLCAmitsurConnection.extend h (descend h T L H)
local notation "R" => recover (Polynomial k) B P T
local notation "res" => GLCAmitsurConnection.restrict h

theorem recover_multiplication (p : Polynomial k) (z : B ⊗[Polynomial k] I) :
    R (representation (res E) (polynomial k p) z) = p • R z := by
  rw [polynomial_apply]
  exact (R).map_smul_of_tower p z

theorem recover_derivative (z : B ⊗[Polynomial k] I) :
    R (representation (res E) (D k) z) = L.op (R z) := by
  rw [representation_D]
  exact recover_horizontal h T L H z

/-- For a flat algebra over the polynomial line, restrict both operators
to d/dX and use the actual Amitsur recovery equivalence. -/
theorem recover_equivariant (a : Weyl k) (z : B ⊗[Polynomial k] I) :
    R (representation (res E) a z) = representation (res L) a (R z) :=
  (equivariant_iff (res E) (res L) ((R).toLinearMap.restrictScalars (Polynomial k))).mpr
    (recover_horizontal h T L H) a z

def recoverWeyl :
    letI := action (res E)
    letI := action (res L)
    (B ⊗[Polynomial k] I) ≃ₗ[Weyl k] P :=
  equivOfHorizontal (res E) (res L) ((R).restrictScalars (Polynomial k))
    (recover_horizontal h T L H)

theorem recoverWeyl_tmul (b : B) (x : I) :
    recoverWeyl h T L H (b ⊗ₜ[Polynomial k] x) = b • x.val := rfl

end Base

section Cover
variable {A : Type w} [CommRing A] [Algebra k A] [Algebra A (Polynomial k)]
  [IsScalarTower k A (Polynomial k)] [Module.Flat A (Polynomial k)]
  {δ : Derivation k A A}
  (h : ∀ a : A, Polynomial.derivative' (algebraMap A (Polynomial k) a) =
    algebraMap A (Polynomial k) (δ a))
  [Module A M] [IsScalarTower k A M] [IsScalarTower A (Polynomial k) M]
  (T : Datum A (Polynomial k) M) (H : Horizontal h T C)

/-- When the cover itself is the polynomial line, the unmodified
recovered connection and the given one yield the same Weyl action. -/
theorem polynomialCover_recovery
    (a : Weyl k) (z : Polynomial k ⊗[A] invariants A (Polynomial k) M T) :
    recover A (Polynomial k) M T
        (representation (GLCAmitsurConnection.extend h (descend h T C H)) a z) =
      representation C a (recover A (Polynomial k) M T z) :=
  (equivariant_iff _ C (recover A (Polynomial k) M T).toLinearMap).mpr
    (recover_horizontal h T C H) a z

end Cover

end
end GLCPolynomialWeyl
