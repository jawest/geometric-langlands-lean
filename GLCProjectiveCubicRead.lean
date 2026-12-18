import GLCProjectiveCubicScale
import GLCAffineFreeLineUnits

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cubic
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart NilGauge Weight Cartier.Direct
open LaurentPolynomial (T invert)
variable {R : Type u} [CommRing R]

/-! Recover the actual coefficients of arbitrary chart restrictions and
detect reduction by pulling them back to the closed affine fibre. -/

local notation "B" => LaurentPolynomial R
local notation "A" => Spec (CommRingCat.of R[X])
local notation "W" => Spec (CommRingCat.of (LaurentPolynomial R))
local notation "M" => ModuleCat.of R[X] R[X]
local notation "N" => ModuleCat.of (LaurentPolynomial R) (LaurentPolynomial R)
local notation "j" i => Spec.map (CommRingCat.ofHom (res R i))

variable {s t : Weights R}

def readIso (f : glued s ≅ glued t) (i : Side.{u}) : tilde M ≅ tilde M :=
  (chartIso s i).symm ≪≫ (pull (chart R i)).mapIso f ≪≫ chartIso t i

def read (f : glued s ≅ glued t) (i : Side.{u}) : R[X]ˣ :=
  (Effective.freeLine_unit (readIso f i)).choose

theorem read_eq (f : glued s ≅ glued t) (i : Side.{u}) :
    (readIso f i).hom = Effective.scale (read f i).val :=
  (Effective.freeLine_unit (readIso f i)).choose_spec

theorem transpose (s : Weights R) (i : Side.{u}) :
    (schemeAdj (chart R i)).homEquiv _ _ (chartIso s i).hom = proj s i :=
  ((schemeAdj (chart R i)).homEquiv _ _).apply_symm_apply _

theorem read_iff (f : glued s ≅ glued t) (a : Side.{u} → R[X]ˣ) (i : Side.{u}) :
    read f i = a i ↔ f.hom ≫ proj t i = proj s i ≫ component a i := by
  rw [← transpose t, ← transpose s, component, ← Adjunction.homEquiv_naturality_left,
    ← Adjunction.homEquiv_naturality_right, ((schemeAdj (chart R i)).homEquiv (glued s) (tilde M)).injective.eq_iff]
  rw [← cancel_epi (chartIso s i).inv, Iso.inv_hom_id_assoc]
  change read f i = a i ↔ (readIso f i).hom = _
  rw [read_eq, Effective.scale_injective.eq_iff, Units.ext_iff]

theorem read_iso {a : Side.{u} → R[X]ˣ} {b : (LaurentPolynomial R)ˣ}
    (h : Aligned s t a b) : read (iso h) = a :=
  funext fun i => (read_iff _ _ _).mpr (iso_chart h i)

theorem read_injective : Function.Injective (read (s := s) (t := t)) := by
  intro f g h
  have l (i : Side.{u}) : f.hom ≫ proj t i = g.hom ≫ proj t i :=
    ((read_iff f (read g) i).mp (congrFun h i)).trans ((read_iff g (read g) i).mp rfl).symm
  exact Iso.ext ((Effective.pb _).hom_ext (l _) (l _))

theorem pull_scale {S : Type u} [CommRing S] (φ : R →+* S) (a : R) :
    (pull (Spec.map (CommRingCat.ofHom φ))).map (Effective.scale a) = 𝟙 _ ↔ φ a = 1 := by
  rw [← cancel_mono (Effective.edgeIso φ 1).hom, Category.id_comp]
  let E := (schemeAdj (Spec.map (CommRingCat.ofHom φ))).homEquiv (tilde (ModuleCat.of R R)) (tilde (ModuleCat.of S S))
  rw [← E.injective.eq_iff]
  unfold E
  rw [Adjunction.homEquiv_naturality_left]
  change Effective.scale a ≫ Effective.edge φ 1 = Effective.edge φ 1 ↔ _
  rw [Effective.scale_square φ 1 1 a (φ a) (by rw [Units.val_one, one_mul,mul_one])]
  unfold Effective.edge
  rw [← Adjunction.homEquiv_naturality_right, E.injective.eq_iff,
    ← Category.comp_id (Effective.edgeIso φ 1).hom, Category.assoc, Category.id_comp,
    cancel_epi, ← Effective.scale_one, Effective.scale_injective.eq_iff]

def fiber (I : Ideal R) :=
  Spec.map (CommRingCat.ofHom (mapRingHom (Ideal.Quotient.mk I)))

theorem near_iff (I : Ideal R) (a : R[X]ˣ) :
    Near I a ↔ a.val.map (Ideal.Quotient.mk I) = 1 := by
  rw [Near, ← map_one (toLaurent (R := R)), ← map_sub]
  have h : Small I (a.val - 1).toLaurent ↔ ∀ n, (a.val-1).coeff n ∈ I :=
    ⟨fun e n => (nat_coeff R _ n) ▸ e n, small_chart⟩
  rw [h, ← sub_eq_zero, ← Polynomial.map_one (Ideal.Quotient.mk I), ← Polynomial.map_sub]
  simp only [Polynomial.ext_iff,coeff_map,coeff_zero, Ideal.Quotient.eq_zero_iff_mem]

def Preserves (I : Ideal R) (f : glued s ≅ glued t) :=
  ∀ i, (pull (fiber I)).map (readIso f i).hom = 𝟙 _

theorem preserves_iff (I : Ideal R) (f : glued s ≅ glued t) :
    Preserves I f ↔ ∀ i, Near I (read f i) := by
  unfold Preserves fiber
  apply forall_congr'
  intro i
  rw [read_eq,pull_scale, near_iff]
  rfl

end
end GLC1.ProjectiveLine.Cubic
