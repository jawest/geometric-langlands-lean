import GLCAffineTildeUnit
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Rank-one sections on the overlap of two affine-line charts

Compute restriction on the regular module's tilde sheaf, and transport
sections using the scheme inversion of D(X) and the unit X^z.
-/

open CategoryTheory Opposite AlgebraicGeometry Polynomial ModuleCat
open LaurentPolynomial (T invert)
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLC1.ProjectiveLine.Overlap
noncomputable section
universe u

/-- The pullback of functions by the automorphism induced on an affine open. -/
private theorem appTop_conjugate {Y : Scheme.{u}} {U : Y.Opens} (h : IsAffineOpen U)
    (f : Γ(Y, U) ⟶ Γ(Y, U)) :
    U.topIso.inv ≫ (h.isoSpec.hom ≫ Spec.map f ≫ h.isoSpec.inv).appTop ≫ U.topIso.hom = f := by
  rw [Scheme.comp_appTop, Scheme.comp_appTop, h.isoSpec_hom_appTop, h.isoSpec_inv_appTop]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Scheme.ΓSpecIso_naturality,
    Iso.inv_hom_id_assoc]

variable {R : Type u} [CommRing R]

/-- Sections of the actual tilde sheaf of the regular module. -/
abbrev Line (U : (Spec (.of R)).Opens) :=
  ↑((tilde (ModuleCat.of R R)).val.obj (op U))

def frame (U : (Spec (.of R)).Opens) : Line U ≃+ Γ(Spec (.of R), U) :=
  (GLCAffineTildeUnit.sections (R := R) (op U)).toAddEquiv

theorem frame_mul (U : (Spec (.of R)).Opens) (a : Γ(Spec (.of R), U)) (t : Line U) :
    frame U (a • t) = a * frame U t :=
  (GLCAffineTildeUnit.sections (R := R) (op U)).map_smul a t

def chart (R : Type u) [CommRing R] : Line (R := R) ⊤ ≃+ R :=
  (frame (R := R) ⊤).trans (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toAddEquiv

theorem chart_smul (f : Γ(Spec (.of R), ⊤)) (s : Line (R := R) ⊤) :
    chart R (f • s) = (Scheme.ΓSpecIso (.of R)).hom f * chart R s := by
  change (Scheme.ΓSpecIso (.of R)).hom (frame _ (f • s)) = _
  rw [frame_mul, map_mul]
  rfl

def restrict (U : (Spec (.of R)).Opens) : Line (R := R) ⊤ → Line U :=
  (tilde (ModuleCat.of R R)).val.map (homOfLE (show U ≤ ⊤ from le_top)).op

theorem frame_restrict (U : (Spec (.of R)).Opens) (s : Line (R := R) ⊤) :
    frame U (restrict U s) = StructureSheaf.toOpen R U (chart R s) := by
  have h : frame (R := R) ⊤ s = (Scheme.ΓSpecIso (.of R)).inv (chart R s) :=
    ((Scheme.ΓSpecIso (.of R)).hom_inv_id_apply _).symm
  let i := homOfLE (show U ≤ ⊤ from le_top)
  change (Spec (CommRingCat.of R)).presheaf.map i.op (frame (R := R) ⊤ s) = _
  rw [h]
  rfl

variable (k : Type u) [Field k]
local notation "Y₀" => Spec (CommRingCat.of k[X])
local notation "L₀" => LaurentPolynomial k

abbrev punctured : (Y₀).Opens := PrimeSpectrum.basicOpen (X : k[X])
local notation "U₀" => punctured k

/-- The two presentations of localization at X. -/
def scalars : Γ(Y₀, U₀) ≃+* L₀ :=
  (IsLocalization.algEquiv (Submonoid.powers (X : k[X]))
    ((Spec.structureSheaf k[X]).val.obj (op (PrimeSpectrum.basicOpen (X : k[X])))) L₀).toRingEquiv

theorem scalars_toOpen (p : k[X]) :
    scalars k (StructureSheaf.toOpen k[X] U₀ p) = p.toLaurent :=
  ((IsLocalization.algEquiv (Submonoid.powers (X : k[X]))
    ((Spec.structureSheaf k[X]).val.obj (op (PrimeSpectrum.basicOpen (X : k[X])))) L₀).commutes p).trans
    (LaurentPolynomial.algebraMap_eq_toLaurent p)

def laurent : Line U₀ ≃+ L₀ := (frame U₀).trans (scalars k).toAddEquiv

theorem laurent_smul (f : Γ(Y₀, U₀)) (s : Line U₀) :
    laurent k (f • s) = scalars k f * laurent k s := by
  change scalars k (frame U₀ (f • s)) = _
  rw [frame_mul, map_mul]
  rfl

theorem laurent_restrict (s : Line (R := k[X]) ⊤) :
    laurent k (restrict U₀ s) = (chart k[X] s).toLaurent := by
  change scalars k (frame U₀ (restrict U₀ s)) = _
  rw [frame_restrict, scalars_toOpen]

def invertRing : Γ(Y₀, U₀) ≃+* Γ(Y₀, U₀) :=
  ((scalars k).trans invert.toRingEquiv).trans (scalars k).symm

/-- The scheme automorphism of the principal open. -/
def inversion : (U₀).toScheme ≅ (U₀).toScheme :=
  let e := (IsAffineOpen.Spec_basicOpen (R := .of k[X]) (X : k[X])).isoSpec
  e ≪≫ Scheme.Spec.mapIso (invertRing k).toCommRingCatIso.symm.op ≪≫ e.symm

/-- Actual pullback along the isomorphism, with sections on the open
identified with global sections of the corresponding open subscheme. -/
def pull : Γ(Y₀, U₀) ⟶ Γ(Y₀, U₀) :=
  (U₀).topIso.inv ≫ (inversion k).hom.appTop ≫ (U₀).topIso.hom

theorem pull_eq : pull k = CommRingCat.ofHom (invertRing k).toRingHom :=
  appTop_conjugate (IsAffineOpen.Spec_basicOpen (R := .of k[X]) (X : k[X]))
    (CommRingCat.ofHom (invertRing k).toRingHom)

theorem scalars_pull (f : Γ(Y₀, U₀)) :
    scalars k (pull k f) = invert (scalars k f) := by
  rw [pull_eq]
  exact (scalars k).apply_symm_apply _

theorem transition_unit (z : ℤ) : IsUnit ((scalars k).symm (T z)) :=
  (LaurentPolynomial.isUnit_T z).map (scalars k).symm

/-- Multiply the pulled-back coefficient by the unit X^z in the first frame. -/
def changeFrame (z : ℤ) (s : Line U₀) : Line U₀ :=
  (frame U₀).symm (pull k (frame U₀ s) * (scalars k).symm (T z))

theorem laurent_changeFrame (z : ℤ) (s : Line U₀) :
    laurent k (changeFrame k z s) = invert (laurent k s) * T z := by
  change scalars k (frame U₀ ((frame U₀).symm _)) = _
  rw [AddEquiv.apply_symm_apply, map_mul, scalars_pull, RingEquiv.apply_symm_apply]
  rfl

theorem changeFrame_involutive (z : ℤ) : Function.Involutive (changeFrame k z) := by
  intro s
  apply (laurent k).injective
  rw [laurent_changeFrame, laurent_changeFrame, map_mul, LaurentPolynomial.involutive_invert,
    LaurentPolynomial.invert_T, LaurentPolynomial.mul_T_assoc, neg_add_cancel,
    LaurentPolynomial.T_zero, mul_one]

def transition (z : ℤ) : Line U₀ ≃+ Line U₀ where
  toFun := changeFrame k z
  invFun := changeFrame k z
  left_inv := changeFrame_involutive k z
  right_inv := changeFrame_involutive k z
  map_add' s t := by
    apply (laurent k).injective
    rw [laurent_changeFrame, map_add, map_add, add_mul, map_add, laurent_changeFrame,
      laurent_changeFrame]

/-- Semilinearity for the actual pullback on functions. -/
theorem transition_smul (z : ℤ) (f : Γ(Y₀, U₀)) (s : Line U₀) :
    transition k z (f • s) = pull k f • transition k z s := by
  apply (frame U₀).injective
  change frame U₀ (changeFrame k z (f • s)) = frame U₀ (pull k f • changeFrame k z s)
  rw [frame_mul U₀ (pull k f), changeFrame, changeFrame, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply, frame_mul, map_mul, mul_assoc]

/-- Matching of the two restricted sections is exactly the Laurent equation
with the transition factor on the second polynomial. -/
theorem matching_iff (z : ℤ) (p q : k[X]) :
    restrict U₀ ((chart k[X]).symm p) =
      transition k z (restrict U₀ ((chart k[X]).symm q)) ↔
      p.toLaurent = invert q.toLaurent * T z := by
  rw [← (laurent k).injective.eq_iff]
  change _ = laurent k (changeFrame k z _) ↔ _
  rw [laurent_changeFrame, laurent_restrict, laurent_restrict,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end
end GLC1.ProjectiveLine.Overlap
