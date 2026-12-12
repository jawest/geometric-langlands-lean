import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Etale.Kaehler

/-!
# A polynomial differential operator on the principal open D(X)

The construction uses Mathlib's formally étale base change for Kähler
differentials. This is the restriction-and-sign test suggested by the
AlgebraicAnalysis localization API (see REUSE.md). It does not construct
the whole ring of differential operators or its sheaf of modules.
-/

namespace GLCAffineOperator

noncomputable section

open TensorProduct

universe u

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
variable [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]

/-- Transport the map out of Kähler differentials through étale base change. -/
def extendDerivation (S : Submonoid A) [IsLocalization S B]
    (d : Derivation k A B) : Derivation k B B := by
  letI : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) S
  exact ((d.liftKaehlerDifferential.liftBaseChange B).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A B).symm.toLinearMap).compDer
      (KaehlerDifferential.D k B)

@[simp]
theorem extendDerivation_algebraMap (S : Submonoid A) [IsLocalization S B]
    (d : Derivation k A B) (a : A) :
    extendDerivation S d (algebraMap A B a) = d a := by
  letI : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) S
  simp [extendDerivation, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    Derivation.liftKaehlerDifferential_comp_D]

omit [Algebra k A] [IsScalarTower k A B] in
/-- A derivation on a localization is determined by its restriction. -/
theorem localizationDerivation_ext (S : Submonoid A) [IsLocalization S B]
    {d e : Derivation k B B} (h : ∀ a : A, d (algebraMap A B a) = e (algebraMap A B a)) :
    d = e := by
  apply Derivation.ext
  intro b
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj S b
  have hd := congrArg d hs
  have he := congrArg e hs
  rw [d.leibniz, h (s : A), h a] at hd
  rw [e.leibniz] at he
  have hm := add_left_cancel (hd.trans he.symm)
  exact ((IsLocalization.map_units B s).mul_right_inj).mp (by simpa only [smul_eq_mul] using hm)

theorem extendDerivation_unique (S : Submonoid A) [IsLocalization S B]
    (d : Derivation k A B) (e : Derivation k B B)
    (h : ∀ a : A, e (algebraMap A B a) = d a) :
    e = extendDerivation S d :=
  localizationDerivation_ext S fun a => (h a).trans (extendDerivation_algebraMap S d a).symm

variable (R : Type*) [CommRing R]

/-- The actual coordinate ring of the basic open where the coordinate is invertible. -/
abbrev AwayX := Localization.Away (Polynomial.X : Polynomial R)

/-- The usual polynomial derivative extended to the basic open, not a formal symbol. -/
def derivAwayX : Derivation R (AwayX R) (AwayX R) :=
  extendDerivation (Submonoid.powers (Polynomial.X : Polynomial R))
    (Polynomial.mkDerivation R (1 : AwayX R))

theorem derivAwayX_apply_polynomial (p : Polynomial R) :
    derivAwayX R (algebraMap (Polynomial R) (AwayX R) p) =
      algebraMap (Polynomial R) (AwayX R) (Polynomial.derivative p) := by
  simp [derivAwayX, Polynomial.mkDerivation_apply, Algebra.smul_def]

theorem derivAwayX_apply_X :
    derivAwayX R (algebraMap (Polynomial R) (AwayX R) Polynomial.X) = 1 := by
  simp [derivAwayX_apply_polynomial]

/-- A check involving a genuinely localized coefficient:
the derivative of the inverse coordinate is minus its square. -/
theorem derivAwayX_apply_invX :
    derivAwayX R (IsLocalization.Away.invSelf (S := AwayX R) (Polynomial.X : Polynomial R)) =
      -(IsLocalization.Away.invSelf (S := AwayX R) (Polynomial.X : Polynomial R))^2 := by
  let x : AwayX R := algebraMap (Polynomial R) (AwayX R) Polynomial.X
  let y : AwayX R := IsLocalization.Away.invSelf (S := AwayX R) (Polynomial.X : Polynomial R)
  have hxy : x * y = 1 := IsLocalization.Away.mul_invSelf (Polynomial.X : Polynomial R)
  have hx : derivAwayX R x = 1 := derivAwayX_apply_X R
  have hd : x * derivAwayX R y + y = 0 := by
    have h := congrArg (derivAwayX R) hxy
    simpa only [Derivation.leibniz, smul_eq_mul, hx, mul_one, Derivation.map_one_eq_zero] using h
  have hh := congrArg (fun z => y * z) hd
  change y * (x * derivAwayX R y + y) = y * 0 at hh
  rw [mul_add, ← mul_assoc, mul_comm y x, hxy, one_mul, mul_zero] at hh
  change derivAwayX R y = -y^2
  exact (eq_neg_of_add_eq_zero_left hh).trans (by rw [pow_two])

/-- The Weyl commutator as an identity of linear maps, with the order explicit. -/
theorem derivation_mul_commutator {C : Type*} [CommRing C] [Algebra R C]
    (d : Derivation R C C) (x : C) (hx : d x = 1) :
    d.toLinearMap.comp (LinearMap.mulLeft R x) -
      (LinearMap.mulLeft R x).comp d.toLinearMap = LinearMap.id := by
  ext b
  change d (x * b) - x * d b = b
  rw [d.leibniz, hx]
  simp [smul_eq_mul]

theorem derivAwayX_commutator :
    (derivAwayX R).toLinearMap.comp
        (LinearMap.mulLeft R (algebraMap (Polynomial R) (AwayX R) Polynomial.X)) -
      (LinearMap.mulLeft R (algebraMap (Polynomial R) (AwayX R) Polynomial.X)).comp
        (derivAwayX R).toLinearMap = LinearMap.id :=
  derivation_mul_commutator R _ _ (derivAwayX_apply_X R)

/-- The same commutator on the original affine line. -/
theorem polynomial_commutator :
    (Polynomial.derivative' (R := R)).toLinearMap.comp (LinearMap.mulLeft R Polynomial.X) -
      (LinearMap.mulLeft R Polynomial.X).comp
        (Polynomial.derivative' (R := R)).toLinearMap = LinearMap.id :=
  derivation_mul_commutator R _ _ (by simp)

end

end GLCAffineOperator
