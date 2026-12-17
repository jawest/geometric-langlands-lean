import GLCProjectiveDualBase

/-! Kähler pullback relative to k[ε], including the overlap inversion as a k[ε]-algebra map. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.DualForms
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective KaehlerDifferential
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "K" => DualNumber k
local notation "A" => DualNumber k[X]
local notation "L" => LaurentPolynomial k
local notation "B" => DualNumber L
local notation "j" i => Spec.map (CommRingCat.ofHom (res k i))

section
variable {F S U : Type u} [CommRing F] [CommRing S] [CommRing U] [Algebra F S] [Algebra F U]
    (f : S →ₐ[F] U)

def pullK : Ω[S⁄F] →ₗ[F] Ω[U⁄F] :=
  letI := f.toRingHom.toAlgebra
  (KaehlerDifferential.map F F S U).restrictScalars F

theorem pullK_D (s : S) : pullK f (D F S s) = D F U (f s) := by
  letI := f.toRingHom.toAlgebra
  exact KaehlerDifferential.map_D F F S U s

theorem pullK_smul (s : S) (w : Ω[S⁄F]) :
    pullK f (s • w) = f s • pullK f w := by
  letI := f.toRingHom.toAlgebra
  change KaehlerDifferential.map F F S U (s • w) = algebraMap S U s • _
  rw [map_smul, IsScalarTower.algebraMap_smul]
  rfl

end

def extendAlg {S U : Type u} [CommRing S] [CommRing U] [Algebra k S] [Algebra k U]
    (f : S →ₐ[k] U) : DualNumber S →ₐ[K] DualNumber U where
  __ := dual f.toRingHom
  commutes' a := TrivSqZeroExt.ext (f.commutes a.fst) (f.commutes a.snd)

def restrictAlg (i : Side.{u}) : A →ₐ[K] B := extendAlg k (Forms.chartRing k i)

def inversion : B →ₐ[K] B := extendAlg k LaurentPolynomial.invert.toAlgHom

def t (n : ℤ) : B := algebraMap L B (T n)

theorem t_mul (a b : ℤ) : t k a * t k b = t k (a+b) := by
  rw [t, t, t, ← map_mul, LaurentPolynomial.T_add]

theorem inverse_D : D K B (t k (-1)) = -(t k (-2)) • D K B (t k 1) := by
  have h : t k (-1) * t k 1 = 1 := by
    rw [t_mul, neg_add_cancel, t, LaurentPolynomial.T_zero, map_one]
  have e := (D K B).leibniz_of_mul_eq_one h
  rw [pow_two, t_mul] at e
  exact e

theorem invert_D : pullK (inversion k) (D K B (t k 1)) =
    -(t k (-2)) • D K B (t k 1) := by
  have h : inversion k (t k 1) = t k (-1) :=
    TrivSqZeroExt.ext (LaurentPolynomial.invert_T 1) (map_zero LaurentPolynomial.invert)
  rw [pullK_D, h, inverse_D]

theorem restrict_coord (i : Side.{u}) :
    restrictAlg k i (coord k) = t k (match i with | .zero => 1 | .infinity => -1) := by
  have h : restrictAlg k i (coord k) = algebraMap L B (Forms.chartRing k i X) :=
    TrivSqZeroExt.ext rfl (map_zero (Forms.chartRing k i))
  rw [h]
  cases i
  · exact congrArg (algebraMap L B) toLaurent_X
  · change algebraMap L B (LaurentPolynomial.invert (toLaurent X)) = _
    rw [toLaurent_X, LaurentPolynomial.invert_T]
    rfl

end
end GLC1.ProjectiveLine.DualForms
