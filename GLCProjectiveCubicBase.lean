import GLCProjectiveCubicGauge
import Mathlib.RingTheory.AdjoinRoot

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cubic
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart NilGauge Weight Cartier.Direct
open LaurentPolynomial (T invert)
variable {R : Type u} [CommRing R]

/-! The coefficient algebra is literally the quotient by the cube of X.
The closed fibre used below is cut out by the augmentation kernel. -/
variable (k : Type u) [Field k]
abbrev Base := AdjoinRoot (X ^ 3 : k[X])
def eps : Base k := AdjoinRoot.root _
def ideal : Ideal (Base k) := Ideal.span {eps k}

theorem cube : eps k ^ 3 = 0 := by
  change (AdjoinRoot.mk (X ^ 3 : k[X]) X) ^ 3 = 0
  rw [← map_pow, AdjoinRoot.mk_self]

theorem square_ne : eps k ^ 2 ≠ 0 := by
  change (AdjoinRoot.mk (X ^ 3 : k[X]) X) ^ 2 ≠ 0
  rw [← map_pow]
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_X.pow 3) (pow_ne_zero 2 X_ne_zero)
    (by rw [natDegree_X_pow,natDegree_X_pow]; decide)

theorem nil : IsNilpotent (ideal k) := by
  refine ⟨3,?_⟩
  rw [ideal,Ideal.span_singleton_pow,cube,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot]

def reduce : Base k →+* k := AdjoinRoot.lift (RingHom.id k) 0 (by simp)

theorem kernel : RingHom.ker (reduce k) = ideal k := by
  ext a
  rw [RingHom.mem_ker,ideal,Ideal.mem_span_singleton]
  constructor
  · induction a using AdjoinRoot.induction_on with
    | _ f =>
      intro h
      rw [reduce,AdjoinRoot.lift_mk,eval₂_at_zero] at h
      exact map_dvd (AdjoinRoot.mk (X ^ 3 : k[X])) (X_dvd_iff.mpr (show f.coeff 0 = 0 from h))
  · rintro ⟨b,rfl⟩
    rw [map_mul,eps,reduce,AdjoinRoot.lift_root,zero_mul]

end
end GLC1.ProjectiveLine.Cubic
