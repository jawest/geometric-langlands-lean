import GLCProjectiveEffectiveLocal

/-! All-open Leibniz identity. The scalar derivative on regular functions is computed by differentiating their germs. -/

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

def scalarD (U : (A).Opens) (a : Γ(A,U)) : Γ(A,U) :=
  sections (R := R) (op U) ((affine d).app U ((sections (R := R) (op U)).symm a))

theorem scalar_germ (U : (A).Opens) (a : Γ(A,U)) (q : U) :
    (scalarD d U a).val q = germ d q.val (a.val q) := by
  refine (read_germ d U ((sections (R := R) (op U)).symm a) q).trans ?_
  exact congrArg (germ d q.val) ((atPrime q.val).apply_symm_apply _)

theorem leibniz (c : R) (U : (A).Opens) (a : Γ(A,U)) (x : Sec (tilde M) U) :
    (localOp d c).app U (a • x) =
      scalarD d U a • x + a • (localOp d c).app U x := by
  have h : (affine d).app U (a • x) =
      scalarD d U a • x + a • (affine d).app U x := by
    apply Subtype.ext
    funext q
    apply (atPrime q.val).injective
    refine (read_germ d U _ q).trans ?_
    change germ d q.val (atPrime q.val (a.val q • x.val q)) =
      atPrime q.val ((scalarD d U a).val q • x.val q + a.val q • (differentiate d U x).val q)
    rw [map_add, atPrime_local_smul, atPrime_local_smul, atPrime_local_smul,
      scalar_germ, read_germ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm _ (atPrime _ _)]
  change (affine d).app U (a • x) + StructureSheaf.toOpen R U c • a • x =
    scalarD d U a • x + a • ((affine d).app U x + StructureSheaf.toOpen R U c • x)
  rw [h, smul_add, add_assoc, smul_comm (show Γ(A,U) from StructureSheaf.toOpen R U c) a x]

end
end GLC1.ProjectiveLine.Effective
