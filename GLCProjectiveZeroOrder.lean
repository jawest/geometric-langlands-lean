import GLCProjectiveZeroFraction

/-! The double commutator with a scalar vanishes. This replaces the characteristic-p trick of clearing p-th powers. -/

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

theorem scalar_rule (U : (A).Opens) (a : R) (x : Sec (tilde M) U) :
    (affine d).app U (StructureSheaf.toOpen R U a • x) =
      StructureSheaf.toOpen R U (d a) • x + StructureSheaf.toOpen R U a • (affine d).app U x := by
  apply Subtype.ext
  funext q
  apply (atPrime q.1).injective
  refine (read_germ d U _ q).trans ?_
  let f := algebraMap R (L q.1)
  change germ d q.1 (atPrime q.1 (f a • x.1 q)) =
    atPrime q.1 (f (d a) • x.1 q + f a • (differentiate d U x).1 q)
  rw [map_add, atPrime_local_smul, atPrime_local_smul, atPrime_local_smul,
    read_germ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, germ_base, add_comm, mul_comm _ (f (d a))]

variable {F : (Spec (CommRingCat.of R)).Modules}

def equation {P : Type u} [AddCommGroup P] (D : P →+ P) (m : P → P) (x : P) : Prop :=
  D (m (m x)) + m (m (D x)) = m (D (m x)) + m (D (m x))

def FirstOrder (D : SectionOp F) : Prop :=
  ∀ (U : (A).Opens) (r : R) (x : Sec F U),
    equation (D.app U) (fun y => StructureSheaf.toOpen R U r • y) x

theorem affine_order : FirstOrder (R := R) (affine d) := by
  intro U r x
  unfold equation
  dsimp only
  rw [scalar_rule, smul_comm (StructureSheaf.toOpen R U (d r)), add_right_comm,
    ← smul_add, ← scalar_rule]

theorem transfer {Y Z : Scheme.{u}} {F : Y.Modules} (f : Y ⟶ Z) (D : SectionOp F)
    (U : Z.Opens) (a : Γ(Z, U)) (x : Sec ((GLCSchemeModulePullback.push f).obj F) U)
    (b : Γ(Y, f ⁻¹ᵁ U)) (e : f.app U a = b)
    (h : equation (D.app (f ⁻¹ᵁ U)) (fun y => b • y) x) :
    equation ((D.direct f).app U) (fun y => a • y) x := by
  subst b
  exact h

theorem direct_order {S : Type u} [CommRing S] {N : (Spec (.of S)).Modules}
    {D : SectionOp N} (h : FirstOrder (R := S) D) (φ : R →+* S) :
    FirstOrder (R := R) (D.direct (Spec.map (CommRingCat.ofHom φ))) := by
  intro U a x
  let g := Spec.map (CommRingCat.ofHom φ)
  refine transfer g D U (StructureSheaf.toOpen R U a) x
    (StructureSheaf.toOpen S (g ⁻¹ᵁ U) (φ a)) ?_ (h (g ⁻¹ᵁ U) (φ a) x)
  exact CategoryTheory.congr_fun (StructureSheaf.toOpen_comp_comap φ U) _

end
end GLC1.ProjectiveLine.RegularDR
