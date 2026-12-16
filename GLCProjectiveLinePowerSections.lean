import GLCProjectiveLinePower

/-!
# Substitution on global sections

Read the action of the scheme map on both chart coefficients.
In positive characteristic this gives exactly the horizontal global
sections of the multiplied twist, without requiring k to be perfect.
-/

open CategoryTheory AlgebraicGeometry Polynomial
set_option warningAsError true
set_option maxHeartbeats 600000

namespace GLC1.ProjectiveLine.Power
noncomputable section
universe u
open Sections Forms TwoChart Connection

variable (k : Type u) [Field k] (p : ℕ)

def chartAction (f : k[X]) : k[X] :=
  (Scheme.ΓSpecIso (.of k[X])).hom
    ((chart k p).appTop ((Scheme.ΓSpecIso (.of k[X])).inv f))

theorem chartAction_eq (f : k[X]) : chartAction k p f = expand k p f := by
  change ((Scheme.ΓSpecIso (.of k[X])).inv ≫ (chart k p).appTop ≫
    (Scheme.ΓSpecIso (.of k[X])).hom) f = _
  rw [chart, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rfl

theorem maps_matching {n : ℤ} {f g : k[X]} (hs : (f, g) ∈ matching k n) :
    (chartAction k p f, chartAction k p g) ∈ matching k (p * n) := by
  have h : chartRing k Side.zero f = chartRing k Side.infinity g * LaurentPolynomial.T n := hs
  have e := congrArg (laurent k p) h
  rw [laurent_chart, map_mul, laurent_chart, laurent_T] at e
  rw [chartAction_eq, chartAction_eq]
  exact e

variable [CharP k p]

theorem chartConnection (n : ℕ) : Compatible k (↑(p * n) : ℤ) 0 0 :=
  Horizontal.divisible k p _ (dvd_mul_right p n)

/-- In characteristic p the two-chart substitution identifies the source
sections with the horizontal kernel on the target twist. -/
def horizontalEquiv (hp : 0 < p) (n : ℕ) :
    Global k (n : ℤ) ≃ₗ[k] Horizontal.Space k (chartConnection k p n) :=
  (globalDegreeEquiv k n).trans
    ((LinearEquiv.ofEq _ _ (congrArg (fun m : ℕ => degreeLE k m)
      (Nat.mul_div_cancel_left n hp).symm)).trans
        (Horizontal.polynomialEquiv k p hp (chartConnection k p n)))

theorem horizontal_pair (hp : 0 < p) (n : ℕ) (s : Global k (n : ℤ)) :
    (globalLinearEquiv k (↑(p * n) : ℤ) (horizontalEquiv k p hp n s).val).val =
      (chartAction k p (globalLinearEquiv k n s).val.1,
       chartAction k p (globalLinearEquiv k n s).val.2) := by
  have h := maps_matching k p (n := n) (f := (globalLinearEquiv k n s).val.1)
    (g := (globalLinearEquiv k n s).val.2) (globalLinearEquiv k n s).property
  rw [← Nat.cast_mul] at h
  refine congrArg Subtype.val (matching_ext
    (s := globalLinearEquiv k (↑(p * n) : ℤ) (horizontalEquiv k p hp n s).val) (t := ⟨_, h⟩) ?_)
  change (globalDegreeEquiv k (p * n) (horizontalEquiv k p hp n s).val).val =
    chartAction k p (globalLinearEquiv k n s).val.1
  rw [horizontalEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Horizontal.polynomialEquiv_apply, chartAction_eq]
  rfl

end
end GLC1.ProjectiveLine.Power
