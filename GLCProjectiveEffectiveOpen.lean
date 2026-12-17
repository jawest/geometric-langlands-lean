import GLCProjectiveLiftStandard
import GLCProjectiveCartierDirectData
import GLCProjectiveLineCharts

/-! The Laurent overlap of the dual-number charts is the actual principal localization. A common denominator handles both coefficients, including the nilpotent part. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Effective
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine Cartier.Direct
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "P" => (k[X] × k[X])
local notation "D" => DualNumber k[X]
local notation "L" => LaurentPolynomial k
local notation "B" => DualNumber L
local notation "A" => Spec (CommRingCat.of D)
local notation "W" => Spec (CommRingCat.of B)

def dual {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    DualNumber R →+* DualNumber S where
  toFun := extend f
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_add' _ _ := TrivSqZeroExt.ext (map_add f _ _) (map_add f _ _)
  map_mul' a b := by
    refine TrivSqZeroExt.ext (map_mul f _ _) ?_
    change f (a.fst*b.snd + a.snd*b.fst) = f a.fst*f b.snd + f a.snd*f b.fst
    rw [map_add, map_mul, map_mul]

def res (i : Side.{u}) : D →+* B := dual (Forms.chartRing k i).toRingHom

def coord : D := (TrivSqZeroExt.inlHom k[X] k[X]) X

theorem localizes :
    letI := (res k Side.zero).toAlgebra
    IsLocalization.Away (coord k) B := by
  letI := (res k Side.zero).toAlgebra
  let l := TrivSqZeroExt.inlHom k[X] k[X]
  let m := TrivSqZeroExt.inlHom L L
  have h (p : k[X]) : algebraMap D B (l p) = m (toLaurent p) :=
    TrivSqZeroExt.ext rfl (map_zero (Forms.chartRing k Side.zero))
  refine { map_units' := ?_, surj' := ?_, exists_of_eq := ?_ }
  · rintro ⟨_,n,rfl⟩
    change IsUnit (algebraMap D B (l X ^ n))
    rw [← map_pow, h, toLaurent_X_pow]
    exact (LaurentPolynomial.isUnit_T _).map m
  · intro a
    obtain ⟨p,q,⟨_,n,rfl⟩,hp,hq⟩ :=
      IsLocalization.surj₂ (Submonoid.powers (X : k[X])) L a.fst a.snd
    refine ⟨((p,q),⟨l (X^n),n,map_pow l X n |>.symm⟩), ?_⟩
    change a * algebraMap D B (l (X^n)) = _
    rw [h]
    refine TrivSqZeroExt.ext hp ?_
    change a.fst * 0 + a.snd * toLaurent (X^n) = toLaurent q
    rw [mul_zero, zero_add]
    exact hq
  · intro a b e
    have hab : a = b := TrivSqZeroExt.ext
      (toLaurent_injective (congrArg TrivSqZeroExt.fst e))
      (toLaurent_injective (congrArg TrivSqZeroExt.snd e))
    exact ⟨1,congrArg ((1 : D) * ·) hab⟩

local notation "j" i => Spec.map (CommRingCat.ofHom (res k i))

instance first_open : IsOpenImmersion (j Side.zero) := by
  letI := (res k Side.zero).toAlgebra
  letI : IsLocalization.Away (coord k) B := localizes k
  exact IsOpenImmersion.of_isLocalization (S := B) (coord k)

def flipRing : B ≃+* B :=
  let f := dual (LaurentPolynomial.invert (R := k)).toRingEquiv.toRingHom
  have h : Function.Involutive f := fun _ => TrivSqZeroExt.ext
    (LaurentPolynomial.involutive_invert _) (LaurentPolynomial.involutive_invert _)
  RingEquiv.ofBijective f h.bijective

def flipIso : W ≅ W := Scheme.Spec.mapIso (flipRing k).toCommRingCatIso.op

theorem reversed : (flipIso k).hom ≫ (j Side.zero) = (j Side.infinity) := by
  change Spec.map (CommRingCat.ofHom (flipRing k).toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  rfl

end
end GLC1.ProjectiveLine.Effective
