import GLCAffineCartierOverlapSheaf
import GLCAffineCartierMatched

/-!
# A chartwise p-flat connection on the glued sheaf

In the overlap variable X the other parameter is Y = X⁻¹, so dX = −X² dY.
We put the form coefficients in the dY frame. The source and target are
actual module sheaves on the glued model. The operator is an additive map
on all opens, natural for restriction. Its Leibniz and p-flatness conditions
are stated in the two coordinate charts.
-/

open CategoryTheory Opposite AlgebraicGeometry ModuleCat Polynomial GLCAffineOperator
open GLCSchemeModulePullback GLCSchemeModuleComposition
open GLC1.ProjectiveLine.TwoChart (model Side)
namespace GLCAffineCartier.Regular
open Punctured TwoChart Geometry
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000

section
variable {R : Type u} [CommRing R] (F : (Spec (.of R)).Modules) (r : R) (hr : IsUnit r)
local notation "A" => Spec (CommRingCat.of R)

private def multiply (U : (A).Opens) (h : IsUnit r) :
    Sec F U ≃ₗ[Γ(A, U)] Sec F U :=
  LinearEquiv.smulOfUnit (h.map (StructureSheaf.toOpen R U).hom).unit

def scaleIso (h : IsUnit r) : F ≅ F :=
  (SheafOfModules.fullyFaithfulForget (A).ringCatSheaf).preimageIso
    (PresheafOfModules.isoMk (fun U => (multiply F r U.unop h).toModuleIso) (by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      exact (F.val.map_smul i (StructureSheaf.toOpen R U.unop r) s).symm))

theorem scaleIso_app (U : (A).Opens) (x : Sec F U) :
    (scaleIso F r hr).hom.val.app (op U) x = StructureSheaf.toOpen R U r • x := rfl

end

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p] (P : Connections k p)
local notation "Q" => forgetPair P
local notation "j₀" => GLC1.ProjectiveLine.TwoChart.chartMap k Side.zero
local notation "j₁" => GLC1.ProjectiveLine.TwoChart.chartMap k Side.infinity
local notation "e₀" => Classical.choose (zero_comparison Q)
local notation "e₁" => Classical.choose (infinity_comparison Q)
local notation "H" => intersection k

section
local notation "A" => Spec (CommRingCat.of k[X])
local notation "S" q => Ideal.primeCompl (PrimeSpectrum.asIdeal q)
local notation "φ" q => Algebra.linearMap k[X] (Localization.AtPrime (PrimeSpectrum.asIdeal q))

theorem derive_add (U : (A).Opens) (x y : Γ(A, U)) :
    derive (scalar k p) U (x + y) = derive (scalar k p) U x + derive (scalar k p) U y :=
  Subtype.ext (funext fun q => (scalar k p).add (S q.1) (φ q.1) (x.1 q) (y.1 q))

theorem derive_mul (U : (A).Opens) (x y : Γ(A, U)) :
    derive (scalar k p) U (x * y) =
      derive (scalar k p) U x * y + x * derive (scalar k p) U y := by
  apply Subtype.ext
  funext q
  exact local_leibniz (T := Localization.AtPrime q.1.asIdeal) (scalar k p) (scalar k p) (S q.1) (φ q.1)
    (GLCAmitsurConnection.regular (derivative' (R := k))).leibniz (x.1 q) (y.1 q)

theorem derive_constant (U : (A).Opens) (a : k) :
    derive (scalar k p) U (StructureSheaf.toOpen k[X] U (C a)) = 0 := by
  rw [derive_toOpen, show (scalar k p).op (C a) = 0 from derivative_C, map_zero]

end

theorem factor_unit (k : Type u) [Field k] : IsUnit (factor k) := by
  rw [factor, map_neg, map_pow]
  exact ((IsLocalization.Away.algebraMap_isUnit (S := AwayX k) (X : k[X])).pow 2).neg

def formChange :=
  scaleIso (tilde (laurentModule (forgetChart P.zero))) (factor k) (factor_unit k)

/-- Model of module-valued one-forms defined by the dX and dY frames. -/
def forms : (model k).Modules := glue H (e₀ ≪≫ formChange P) e₁

def connection : Matched H e₀ e₁ (formChange P) (chartAction P.zero) (chartAction P.infinity) :=
  Classical.choice (matched H e₀ e₁ (formChange P) _ _ (overlapAction P.zero)
    ((overlapAction P.zero).scale (factor k)) (zero_covariant P) (infinity_covariant P)
    (fun U x => scaleIso_app _ _ _ U ((overlapAction P.zero).app U x)))

def nabla (U : (model k).Opens) : Sec (sheaf Q) U →+ Sec (forms P) U :=
  (connection P).app U

theorem nabla_res {U V : (model k).Opens} (i : V ⟶ U) (x : Sec (sheaf Q) U) :
    nabla P V ((sheaf Q).val.map i.op x) = (forms P).val.map i.op (nabla P U x) :=
  (connection P).res i x

theorem nabla_zero (U : (model k).Opens) (x : Sec (sheaf Q) U) :
    (left H (e₀ ≪≫ formChange P) e₁).val.app (op U) (nabla P U x) =
      (chartAction P.zero).app (j₀ ⁻¹ᵁ U) ((left H e₀ e₁).val.app (op U) x) :=
  (connection P).first U x

theorem nabla_infinity (U : (model k).Opens) (x : Sec (sheaf Q) U) :
    (right H (e₀ ≪≫ formChange P) e₁).val.app (op U) (nabla P U x) =
      (chartAction P.infinity).app (j₁ ⁻¹ᵁ U) ((right H e₀ e₁).val.app (op U) x) :=
  (connection P).second U x

def zeroConnection : FlatChart k p ((pull j₀).obj (sheaf Q)) :=
  liftChart (recoverZero Q) (regularChart P.zero.affine)

def infinityConnection : FlatChart k p ((pull j₁).obj (sheaf Q)) :=
  liftChart (recoverInfinity Q) (regularChart P.infinity.affine)

theorem recover_zero :
    Horizontal (zeroConnection P).D (chartAction P.zero) (recoverZero Q).hom ∧
    Horizontal (chartAction P.zero) (zeroConnection P).D (recoverZero Q).inv :=
  ⟨transport_hom _ _, transport_inv _ _⟩

theorem recover_infinity :
    Horizontal (infinityConnection P).D (chartAction P.infinity) (recoverInfinity Q).hom ∧
    Horizontal (chartAction P.infinity) (infinityConnection P).D (recoverInfinity Q).inv :=
  ⟨transport_hom _ _, transport_inv _ _⟩

end
end GLCAffineCartier.Regular
