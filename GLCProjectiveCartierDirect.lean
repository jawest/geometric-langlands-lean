import GLCProjectiveCartierSheaf
import GLCAffineCartierCovariance

/-! Compare restriction of the regular module with direct image on Spec.
The comparison sends a numerator to the same regular function upstairs. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCAffineTildeHomUnique GLCAffineTildeLocalQuotient GLCSchemeModulePullback
open GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cartier.Direct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
local notation "A" => Spec (CommRingCat.of R)
local notation "B" => Spec (CommRingCat.of S)
local notation "F" => Spec.map (CommRingCat.ofHom φ)

def restricted : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars φ).obj (ModuleCat.of S S)

abbrev target := (push F).obj (SheafOfModules.unit (B).ringCatSheaf)

theorem pull_const (U : (A).Opens) (r : R) :
    (F).app U (StructureSheaf.toOpen R U r) =
      StructureSheaf.toOpen S (F ⁻¹ᵁ U) (φ r) := by
  have h := toPushUnit_specFraction (CommRingCat.ofHom φ)
    U r 1 (fun p _ => p.asIdeal.primeCompl.one_mem)
  rw [toPushUnit_app] at h
  rw [StructureSheaf.toOpen_eq_const, StructureSheaf.toOpen_eq_const]
  simpa only [map_one] using h

def constants : restricted φ ⟶ Global (target φ) :=
  ModuleCat.ofHom (X := restricted φ) (Y := Global (target φ)) {
    toFun m := StructureSheaf.toOpen S ⊤ m
    map_add' a b := map_add (StructureSheaf.toOpen S ⊤).hom (show S from a) b
    map_smul' r m := by
      change StructureSheaf.toOpen S ⊤ (φ r * (show S from m)) =
        (show (Spec.structureSheaf S).val.obj (op ⊤) from (F).app ⊤ (StructureSheaf.toOpen R ⊤ r)) *
          StructureSheaf.toOpen S ⊤ m
      exact (map_mul (StructureSheaf.toOpen S ⊤).hom (φ r) (show S from m)).trans
        (congrArg (fun t : (Spec.structureSheaf S).val.obj (op ⊤) => t * StructureSheaf.toOpen S ⊤ m)
          (pull_const φ ⊤ r).symm) }

def compare : tilde (restricted φ) ⟶ target φ :=
  GLCAffineTildeFromGlobal.fromGlobal (G := target φ) (constants φ)

theorem compare_num (U : (A).Opens) (m : S) :
    (compare φ).val.app (op U) (numerator (restricted φ) U m) =
      StructureSheaf.toOpen S (F ⁻¹ᵁ U) m := by
  let j : U ⟶ (⊤ : (A).Opens) := homOfLE le_top
  have h := GLCAffineTildeFromGlobal.fromGlobal_numerator (G := target φ) (constants φ) m
  change (compare φ).val.app (op U)
    ((tilde (restricted φ)).val.map j.op (numerator (restricted φ) ⊤ m)) = _
  rw [PresheafOfModules.naturality_apply, show
    (compare φ).val.app (op ⊤) (numerator (restricted φ) ⊤ m) = constants φ m from h]
  rfl

theorem compare_scale (U : (A).Opens) (r : R) (s : Sec (tilde (restricted φ)) U) :
    (compare φ).val.app (op U) (StructureSheaf.toOpen R U r • s) =
      StructureSheaf.toOpen S (F ⁻¹ᵁ U) (φ r) *
        (show (Spec.structureSheaf S).val.obj (op (F ⁻¹ᵁ U)) from (compare φ).val.app (op U) s) := by
  exact (((compare φ).val.app (op U)).hom.map_smul (StructureSheaf.toOpen R U r) s).trans
    (congrArg (fun t : (Spec.structureSheaf S).val.obj (op (F ⁻¹ᵁ U)) => t *
      (show (Spec.structureSheaf S).val.obj (op (F ⁻¹ᵁ U)) from (compare φ).val.app (op U) s))
      (pull_const φ U r))

theorem basic (r : R) : F ⁻¹ᵁ PrimeSpectrum.basicOpen r = PrimeSpectrum.basicOpen (φ r) :=
  PrimeSpectrum.comap_basicOpen φ r

end
end GLC1.ProjectiveLine.Cartier.Direct
