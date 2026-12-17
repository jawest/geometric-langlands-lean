import GLCProjectiveCartierGlobalDerivative
import GLCAffineOperator

/-! Localizing the affine Kähler derivative at each prime. Differentiating s x = b gives a regular fraction with denominator s². -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.RegularDR
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open AlgebraicGeometry ModuleCat GLCAffineTildeUnit GLCAffineTildeHomUnique
open GLCAffineCartier.Regular GLCAffineOperator
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] (d : Derivation k R R)
local notation "A" => Spec (CommRingCat.of R)
local notation "M" => ModuleCat.of R R
local notation "L" q => Localization.AtPrime (PrimeSpectrum.asIdeal q)

def germ (q : PrimeSpectrum.Top R) : Derivation k (L q) (L q) :=
  extendDerivation q.asIdeal.primeCompl ((Algebra.linearMap R (L q)).compDer d)

theorem germ_base (q : PrimeSpectrum.Top R) (m : R) :
    germ d q (algebraMap R (L q) m) = algebraMap R (L q) (d m) :=
  extendDerivation_algebraMap _ _ _

theorem quotient_rule (q : PrimeSpectrum.Top R) (b s : R) (x : L q)
    (h : x * algebraMap R (L q) s = algebraMap R (L q) b) :
    germ d q x * algebraMap R (L q) (s ^ 2) =
      algebraMap R (L q) (s * d b - b * d s) := by
  have a := congrArg (germ d q) h
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, germ_base, germ_base] at a
  rw [map_pow, map_sub, map_mul, map_mul, ← a, ← h]
  ring

def differentiate (U : (A).Opens) (x : Sec (tilde M) U) : Sec (tilde M) U :=
  ⟨fun q => (atPrime q.1).symm (germ d q.1 (atPrime q.1 (x.1 q))), fun q => by
    obtain ⟨V, hv, i, b, s, e⟩ := x.2 q
    refine ⟨V, hv, i, s * d b - b * d s, s ^ 2, fun t => ?_⟩
    refine ⟨show s ^ 2 ∈ t.1.asIdeal.primeCompl from pow_mem (e t).1 _, ?_⟩
    apply (atPrime_chart t.1 _ _ _).mpr
    erw [LinearEquiv.apply_symm_apply]
    exact quotient_rule d t.1 b s _ ((atPrime_chart t.1 _ b s).mp (e t).2)⟩

theorem read_germ (U : (A).Opens) (x : Sec (tilde M) U) (q : U) :
    atPrime q.1 ((differentiate d U x).1 q) = germ d q.1 (atPrime q.1 (x.1 q)) :=
  (atPrime q.1).apply_symm_apply _

def affine : SectionOp (tilde M) where
  app U := AddMonoidHom.mk' (differentiate d U) (by
    intro x y
    apply Subtype.ext
    funext q
    apply (atPrime q.1).injective
    change atPrime q.1 ((differentiate d U (x+y)).1 q) =
      atPrime q.1 ((differentiate d U x).1 q + (differentiate d U y).1 q)
    rw [map_add, read_germ, read_germ, read_germ]
    change germ d q.1 (atPrime q.1 (x.1 q + y.1 q)) = _
    rw [map_add, map_add])
  res _ _ := rfl

theorem on_numerator (U : (A).Opens) (m : R) :
    (affine d).app U (numerator M U m) = numerator M U (d m) := by
  apply Subtype.ext
  funext q
  apply (atPrime q.1).injective
  refine (read_germ d U (numerator M U m) q).trans ?_
  change germ d q.1 (atPrime q.1 (LocalizedModule.mkLinearMap _ R m)) =
    atPrime q.1 (LocalizedModule.mkLinearMap _ R (d m))
  rw [atPrime_numerator, atPrime_numerator, germ_base]

end
end GLC1.ProjectiveLine.RegularDR
