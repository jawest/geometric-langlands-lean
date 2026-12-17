import GLCProjectiveEffectiveOpen
import GLCProjectiveZeroCovariance

/-! Extend the k-derivative coefficientwise, killing ε. Add a regular form and compute the operator on numerators and all local fractions. -/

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

open RegularDR GLCAffineTildeUnit
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] (d : Derivation k R R)
local notation "M" => ModuleCat.of R R
local notation "A" => Spec (CommRingCat.of R)

def relative : Derivation k (DualNumber R) (DualNumber R) where
  toFun := extend d
  map_add' _ _ := TrivSqZeroExt.ext (map_add d _ _) (map_add d _ _)
  map_smul' c a := TrivSqZeroExt.ext (map_smul d.toLinearMap c a.fst) (map_smul d.toLinearMap c a.snd)
  map_one_eq_zero' := TrivSqZeroExt.ext (Derivation.map_one_eq_zero d) (map_zero d)
  leibniz' a b := extended_leibniz d (map_add d) (Derivation.leibniz d) a b

theorem relative_constant (c : DualNumber k) :
    relative d (dual (algebraMap k R) c) = 0 :=
  TrivSqZeroExt.ext (d.map_algebraMap c.fst) (d.map_algebraMap c.snd)

variable (a : R)
def localOp : SectionOp (tilde M) where
  app U := AddMonoidHom.mk' (fun x => (affine d).app U x + StructureSheaf.toOpen R U a • x)
    (by intro x y; dsimp only; rw [map_add, smul_add, add_add_add_comm])
  res i x := by
    apply Subtype.ext
    funext q
    rfl

theorem local_num (U : (A).Opens) (m : R) :
    (localOp d a).app U (numerator M U m) = numerator M U (d m + a*m) := by
  change (affine d).app U (numerator M U m) + StructureSheaf.toOpen R U a • numerator M U m = _
  rw [on_numerator]
  apply Subtype.ext
  funext q
  apply (atPrime q.1).injective
  let f := algebraMap R (Localization.AtPrime q.1.asIdeal)
  let l := LocalizedModule.mkLinearMap q.1.asIdeal.primeCompl R
  change atPrime q.1 (l (d m) + f a • l m) = atPrime q.1 (l (d m + a*m))
  unfold l f
  rw [map_add, atPrime_local_smul, atPrime_numerator, atPrime_numerator, atPrime_numerator,
    map_add, map_mul]

theorem order : FirstOrder (R := R) (localOp d a) := by
  intro U r x
  have h := affine_order d U r x
  let t := StructureSheaf.toOpen R U r
  let b := StructureSheaf.toOpen R U a
  change ((affine d).app U (t • t • x) + b • t • t • x) +
    t • t • ((affine d).app U x + b • x) =
    t • ((affine d).app U (t • x) + b • t • x) + t • ((affine d).app U (t • x) + b • t • x)
  rw [smul_add, smul_add, smul_add, add_add_add_comm,
    add_add_add_comm (t • (affine d).app U (t • x)), smul_comm b t, smul_comm b t]
  exact congrArg (· + _) h

end
end GLC1.ProjectiveLine.Effective
