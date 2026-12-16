import GLCPrincipalOperators
import GLCLaurentOperators

/-!
# Restrict polynomial differential operators to D(g)

The polynomial source uses the checked Weyl comparison. We prove the
restriction law on the iterated localization itself and compare the
case g = X with the existing Laurent action.
-/

namespace GLCPrincipal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

open GLCPolynomialWeyl (differentialEquiv D X)
variable (k : Type u) [Field k]
local notation "P" => GLCPolynomialWeyl.finiteOrder k

theorem polynomial_order (n : ℕ) (F : Op k (Polynomial k)) :
    F ∈ orderLe k (Polynomial k) n ↔ F ∈ GLCPolynomialWeyl.orderLe k n := by
  induction n generalizing F with
  | zero =>
    rw [order_zero, GLCPolynomialWeyl.order_zero]
    rfl
  | succ n ih =>
    rw [order_succ, GLCPolynomialWeyl.order_succ]
    exact forall_congr' fun _ => ih _

def polynomial : P →ₐ[k] finiteOrder k (Polynomial k) :=
  Subalgebra.inclusion (by
    rintro F ⟨n,hn⟩
    exact ⟨n,(polynomial_order k n F).mpr hn⟩)

local instance atOne : IsLocalization.Away (1 : Polynomial k) (Polynomial k) :=
  IsLocalization.away_of_isUnit_of_bijective (Polynomial k) isUnit_one Function.bijective_id

variable [CharZero k]

section Open
variable (R : Type u) [CommRing R] [Algebra k R] [Algebra (Polynomial k) R] [IsScalarTower k (Polynomial k) R]
  (g : Polynomial k) [IsLocalization.Away g R]
local notation "ι" => algebraMap (Polynomial k) R

/-- Canonical restriction from the polynomial algebra to a model of D(g). -/
def restrict : P →ₐ[k] finiteOrder k R :=
  (transition k (Polynomial k) 1 R g (Algebra.ofId (Polynomial k) R)).comp (polynomial k)

theorem restrict_apply (F : P) (p : Polynomial k) :
    (restrict k R g F).val (ι p) = ι (F.val p) :=
  transition_apply k (Polynomial k) 1 R g (Algebra.ofId (Polynomial k) R) (polynomial k F) p

theorem restrict_unique (F : P) (G : finiteOrder k R)
    (e : ∀ p : Polynomial k, G.val (ι p) = ι (F.val p)) : G = restrict k R g F :=
  finite_ext k R g G _ fun p => (e p).trans (restrict_apply k R g F p).symm

theorem restrict_order_iff (hg : g ≠ 0) (F : P) (n : ℕ) :
    (restrict k R g F).val ∈ orderLe k R n ↔ F.val ∈ GLCPolynomialWeyl.orderLe k n :=
  (transition_order_iff k (Polynomial k) 1 R g (Algebra.ofId (Polynomial k) R) hg (polynomial k F) n).trans
    (polynomial_order k n F.val)

theorem restrict_injective (hg : g ≠ 0) : Function.Injective (restrict k R g) := by
  intro F G e
  have h : polynomial k F = polynomial k G :=
    transition_injective k (Polynomial k) 1 R g (Algebra.ofId (Polynomial k) R) hg e
  have he := congrArg Subtype.val h
  exact Subtype.ext he

theorem restrict_D :
    (restrict k R g (differentialEquiv k (D k))).val = (deriv k R g).toLinearMap := by
  have e : (⟨(deriv k R g).toLinearMap, 1, order_deriv k R g⟩ : finiteOrder k R) =
      restrict k R g (differentialEquiv k (D k)) := by
    apply restrict_unique
    intro p
    rw [GLCPolynomialWeyl.differentialEquiv_apply, GLCPolynomialWeyl.ordinary_D]
    exact deriv_polynomial k R g p
  exact congrArg Subtype.val e.symm

theorem restrict_X :
    (restrict k R g (differentialEquiv k (X k))).val = mult k R (ι Polynomial.X) := by
  have e : (⟨mult k R (ι Polynomial.X), 0, mult_order_zero k R _⟩ : finiteOrder k R) =
      restrict k R g (differentialEquiv k (X k)) := by
    apply restrict_unique
    intro p
    rw [GLCPolynomialWeyl.differentialEquiv_apply, GLCPolynomialWeyl.ordinary_X,
      GLCPolynomialWeyl.mult_apply, map_mul]
    rfl
  exact congrArg Subtype.val e.symm

theorem restrict_trans (S : Type u) [CommRing S] [Algebra k S] [Algebra (Polynomial k) S]
    [IsScalarTower k (Polynomial k) S] (h : Polynomial k) [IsLocalization.Away h S] (f : R →ₐ[(Polynomial k)] S) (F : P) :
    transition k R g S h f (restrict k R g F) = restrict k S h F := by
  apply restrict_unique
  intro p
  rw [← f.commutes p, transition_apply, restrict_apply, AlgHom.commutes]

/-- Restriction to D(g), followed by inverting h on D(g), agrees with
direct restriction to D(gh) in the same iterated ring. -/
theorem restrict_iterated (h : Polynomial k) (F : P) :
    let S := Localization.Away (ι h)
    transition k R g S (g*h) (IsScalarTower.toAlgHom (Polynomial k) R S) (restrict k R g F) =
      restrict k S (g*h) F :=
  restrict_trans k R g _ (g*h) _ F

end Open

theorem restrict_away (g : Polynomial k) (hg : g ≠ 0) (F : P) (n : ℕ) :
    (restrict k (Localization.Away g) g F).val ∈ orderLe k (Localization.Away g) n ↔
      F.val ∈ GLCPolynomialWeyl.orderLe k n :=
  restrict_order_iff k _ g hg F n

section Laurent
local notation "L" => LaurentPolynomial k
local instance tower : IsScalarTower k (Polynomial k) L :=
  IsScalarTower.of_algebraMap_eq fun r => by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.algebraMap_eq,
      Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap]

omit [CharZero k] in
theorem laurent_order (n : ℕ) (F : Op k L) :
    F ∈ orderLe k L n ↔ F ∈ GLCLaurent.orderLe k n := by
  induction n generalizing F with
  | zero =>
    rw [order_zero, GLCLaurent.order_zero]
    rfl
  | succ n ih =>
    rw [order_succ, GLCLaurent.order_succ]
    exact forall_congr' fun _ => ih _

/-- The general extension agrees on all Laurent fractions with the
previously constructed restriction in the projective-line overlap. -/
theorem restrict_laurent (F : P) :
    (restrict k L Polynomial.X F).val = (GLCLaurent.restrict k F).val := by
  obtain ⟨n,hn⟩ := (GLCLaurent.restrict k F).property
  have e : (⟨(GLCLaurent.restrict k F).val, n, (laurent_order k n _).mpr hn⟩ :
      finiteOrder k L) = restrict k L Polynomial.X F := by
    apply restrict_unique
    intro p
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, LaurentPolynomial.algebraMap_eq_toLaurent]
    exact GLCLaurent.restrict_apply k F p
  exact congrArg Subtype.val e.symm

end Laurent
end
end GLCPrincipal
