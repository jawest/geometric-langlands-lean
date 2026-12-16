import GLCAffineCartierRoundTrip

/-!
# Testing derivations on arbitrary opens of the polynomial chart

Every open in the affine line over a field is principal. Every regular
function there can consequently be tested by clearing a single denominator.
-/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Polynomial
namespace GLCAffineCartier.Forms
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable {k : Type u} [Field k]
abbrev line (k : Type u) [Field k] := Spec (CommRingCat.of k[X])

theorem principal (U : (line k).Opens) : ∃ f : k[X], U = PrimeSpectrum.basicOpen f := by
  let V : Opens (PrimeSpectrum.Top k[X]) := U
  obtain ⟨I, h⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp V.isOpen.isClosed_compl
  refine ⟨Submodule.IsPrincipal.generator I, ?_⟩
  change V = _
  apply SetLike.coe_injective
  rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, ← PrimeSpectrum.zeroLocus_span,
    show Ideal.span {Submodule.IsPrincipal.generator I} = I from
      Submodule.IsPrincipal.span_singleton_generator I, ← h, compl_compl]

abbrev poly (U : (line k).Opens) : k[X] →+* Γ(line k, U) :=
  (StructureSheaf.toOpen k[X] U).hom

theorem fraction (U : (line k).Opens) (a : Γ(line k, U)) :
    ∃ s b : k[X], IsUnit (poly U s) ∧ a * poly U s = poly U b := by
  obtain ⟨f, rfl⟩ := principal U
  obtain ⟨z, hz⟩ := StructureSheaf.toBasicOpen_surjective k[X] f a
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj f z
  refine ⟨f ^ n, b, ?_, ?_⟩
  · rw [map_pow]
    exact (StructureSheaf.isUnit_to_basicOpen_self k[X] f).pow _
  · rw [← map_pow] at hb
    have he := congrArg (StructureSheaf.toBasicOpen k[X] f) hb
    rw [map_mul, hz] at he
    unfold poly
    rw [← StructureSheaf.localization_toBasicOpen]
    exact he

section
variable {R S M : Type u} [CommRing R] [CommRing S] [AddCommGroup M] [Module S M]

def Rule (φ : R →+* S) (d : R → M) : Prop :=
  (∀ a b, d (a + b) = d a + d b) ∧
  ∀ a b, d (a * b) = φ b • d a + φ a • d b

theorem fraction_ext (i : k[X] →+* R)
    (frac : ∀ a, ∃ s b, IsUnit (i s) ∧ a * i s = i b)
    (φ : R →+* S) (d e : R → M) (hd : Rule φ d) (he : Rule φ e)
    (hc : ∀ a, d (i (C a)) = e (i (C a))) (hx : d (i X) = e (i X)) (a : R) :
    d a = e a := by
  have hp (f : k[X]) : d (i f) = e (i f) := by
    induction f using Polynomial.induction_on with
    | C c => exact hc c
    | add f g hf hg => rw [map_add, hd.1, he.1, hf, hg]
    | monomial n c ih => rw [pow_succ, ← mul_assoc, map_mul, hd.2, he.2, hx, ih]
  obtain ⟨s, b, hs, hb⟩ := frac a
  have h := hp b
  rw [← hb, hd.2, he.2, hp s] at h
  exact (hs.map φ).smul_left_cancel.mp (add_right_cancel h)

end
end
end GLCAffineCartier.Forms
