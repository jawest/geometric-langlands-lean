import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
The square chart x ↦ u² on the Laurent line over ℚ.  We prove the square-zero
lifting property directly, including uniqueness on the specified sheet.
-/

namespace GLCJet.SquareChart
noncomputable section
open LaurentPolynomial
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

abbrev P := MvPolynomial (Fin 1) ℚ
abbrev B := LaurentPolynomial ℚ
def u : B := T 1
def x : P := MvPolynomial.X 0
def chart : P →ₐ[ℚ] B := MvPolynomial.aeval fun _ => u ^ 2

theorem u_unit : IsUnit u := isUnit_T _
theorem chart_x : chart x = u ^ 2 := MvPolynomial.aeval_X _ _

theorem hom_ext {S : Type} [CommRing S] (f g : B →+* S) (h : f u = g u) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial ℚ))
  apply Polynomial.ringHom_ext
  · intro a
    exact RingHom.congr_fun (RingHom.ext_rat
      ((f.comp Polynomial.toLaurent).comp Polynomial.C)
      ((g.comp Polynomial.toLaurent).comp Polynomial.C)) a
  · change f (Polynomial.toLaurent Polynomial.X) = g (Polynomial.toLaurent Polynomial.X)
    rw [Polynomial.toLaurent_X]
    exact h

theorem root_unique {S : Type} [CommRing S] {I : Ideal S} (hi : IsNilpotent I)
    {a b : S} (ha : IsUnit (2*a)) (hs : a^2 = b^2)
    (he : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b) : a = b := by
  have h : IsUnit (a + b) := by
    apply (hi.isUnit_quotient_mk_iff).mp
    rw [map_add, ← he, ← two_mul, ← map_ofNat (Ideal.Quotient.mk I) 2, ← map_mul]
    exact ha.map _
  apply h.mul_right_cancel
  linear_combination hs

theorem two_unit {S : Type} [CommRing S] (q : ℚ →+* S) : IsUnit (2:S) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0)).map q

section
local instance : Algebra P B := chart.toAlgebra

theorem tower : IsScalarTower ℚ P B :=
  IsScalarTower.of_algebraMap_eq fun r => (chart.commutes r).symm

theorem formallyEtale : Algebra.FormallyEtale P B := by
  constructor
  intro S _ _ I hi
  let π := Ideal.Quotient.mk I
  let q := (algebraMap P S).comp (algebraMap ℚ P)
  have hu := two_unit q
  have sq (f : B →ₐ[P] S) : f u ^ 2 = algebraMap P S x := by
    rw [← map_pow, ← chart_x]
    exact f.commutes x
  constructor
  · intro f g h
    apply AlgHom.coe_ringHom_injective
    apply hom_ext
    exact root_unique (I := I) ⟨2, hi⟩ (hu.mul (u_unit.map f)) ((sq f).trans (sq g).symm)
      (DFunLike.congr_fun h u)
  · intro f
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (f u)
    have au : IsUnit a := (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hi⟩).mp
      (by rw [ha]; exact u_unit.map f)
    let d := algebraMap P S x - a^2
    have hd : π d = 0 := by
      rw [show d = algebraMap P S x - a^2 from rfl, map_sub, map_pow, ha,
        ← map_pow, ← chart_x, sub_eq_zero]
      exact (f.commutes x).symm
    have hd2 : d ^ 2 = 0 := by
      have h := Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp hd) 2
      rwa [hi, Ideal.mem_bot] at h
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp (hu.mul au)
    let b := a + v*d
    have hb : π b = f u := by rw [show b = a + v*d from rfl, map_add,map_mul,hd,mul_zero,add_zero]; exact ha
    have hb2 : b^2 = algebraMap P S x := by
      change (a + v*d)^2 = _
      have hd' : d = algebraMap P S x - a^2 := rfl
      linear_combination d * hv + v^2 * hd2 + hd'
    have bu : IsUnit b := (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hi⟩).mp
      (by rw [hb]; exact u_unit.map f)
    let g := LaurentPolynomial.eval₂ q bu.unit
    have gu : g u = b := by simp [g,u]
    have cg : g.comp chart.toRingHom = algebraMap P S := by
      apply MvPolynomial.ringHom_ext' (RingHom.ext_rat _ _)
      intro i
      change g (chart (MvPolynomial.X i)) = _
      rw [chart, MvPolynomial.aeval_X, map_pow, gu, hb2]
      rw [Subsingleton.elim i 0]
      rfl
    let G : B →ₐ[P] S := { g with commutes' := RingHom.congr_fun cg }
    refine ⟨G, ?_⟩
    apply AlgHom.coe_ringHom_injective
    apply hom_ext
    change π (g u) = f u
    rw [gu,hb]

end
end
end GLCJet.SquareChart
