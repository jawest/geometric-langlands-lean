import GLCProjectiveLineBase
import GLCProjectiveLineCharts
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
## Standard Proj and the inversion-glued model over the field

Compute degree-zero localization by dehomogenization and use the actual
Proj basic-open maps. The two maps from the product open have the same
Laurent coordinates as the two legs of the glued pullback. This supplies
the gluing condition in both directions, including the structure maps.
-/

namespace GLC1.ProjectiveLine.Standard
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 1200
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]
local notation "S₀" => MvPolynomial (Fin 2) k
local notation "G₀" => MvPolynomial.homogeneousSubmodule (Fin 2) k
local notation "Tvar" => (MvPolynomial.X : Fin 2 → S₀)
local notation "P₀" => Polynomial k
local notation "A₀" => Spec (CommRingCat.of (Polynomial k))
local notation "U₀" => Overlap.punctured k

section
open MvPolynomial

/-- Scaling every variable scales a homogeneous numerator by the corresponding power. -/
theorem homogeneous_scale {R : Type*} [CommRing R] (φ ψ : S₀ →+* R) (t : R)
    (hc : ∀ a : k, φ (C a) = ψ (C a)) (hx : ∀ i, φ (X i) = ψ (X i) * t)
    {n : ℕ} (p : S₀) (h : p ∈ G₀ n) : φ p = ψ p * t ^ n := by
  change p.IsHomogeneous n at h
  rw [← p.support_sum_monomial_coeff, map_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have e : ∑ i ∈ d.support, d i = n := by
    simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum]
      using h (mem_support_iff.mp hd)
  rw [monomial_eq, Finsupp.prod]
  simp only [map_mul, hc, map_prod, map_pow, hx, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, e, mul_assoc]

end

section
open MvPolynomial HomogeneousLocalization

abbrev Chart (k : Type u) [Field k] (i : Fin 2) :=
  Away (homogeneousSubmodule (Fin 2) k) (X i)

theorem linear (k : Type u) [Field k] (i : Fin 2) :
    X i ∈ homogeneousSubmodule (Fin 2) k 1 := isHomogeneous_X _ _

/-- The opposite coordinate divided by the coordinate defining the open. -/
def ratio (k : Type u) [Field k] (i : Fin 2) : Chart k i :=
  Away.mk _ (linear k i) 1 (X i.rev) (by simpa using linear k i.rev)

def constZero (k : Type u) [Field k] : k →+* (homogeneousSubmodule (Fin 2) k 0) where
  toFun a := ⟨C a, isHomogeneous_C _ _⟩
  map_zero' := Subtype.ext (map_zero C)
  map_one' := Subtype.ext (map_one C)
  map_add' a b := Subtype.ext (map_add C a b)
  map_mul' a b := Subtype.ext (map_mul C a b)

def coeff (k : Type u) [Field k] (i : Fin 2) : k →+* Chart k i :=
  (fromZeroRingHom _ _).comp (constZero k)

/-- Send the polynomial variable to the ratio and constants through degree zero. -/
def write (k : Type u) [Field k] (i : Fin 2) : Polynomial k →+* Chart k i :=
  Polynomial.eval₂RingHom (coeff k i) (ratio k i)

variable (i : Fin 2)

theorem write_C (a : k) : write k i (Polynomial.C a) = coeff k i a :=
  Polynomial.eval₂_C _ _

theorem write_X (k : Type u) [Field k] (j : Fin 2) :
    write k j Polynomial.X = ratio k j :=
  Polynomial.eval₂_X _ _

def substitute (k : Type u) [Field k] (i : Fin 2) : MvPolynomial (Fin 2) k →+* Polynomial k :=
  eval₂Hom Polynomial.C (fun j => if i = j then 1 else Polynomial.X)

theorem substitute_self : substitute k i (Tvar i) = 1 := by
  simp only [substitute, eval₂Hom_X', if_pos rfl, if_true]

theorem substitute_other : substitute k i (Tvar i.rev) = Polynomial.X := by
  have h : i ≠ i.rev := by fin_cases i <;> decide
  simp only [substitute, eval₂Hom_X', if_neg h]

/-- Dehomogenize by setting the denominator variable to one. -/
def read (k : Type u) [Field k] (i : Fin 2) : Chart k i →+* Polynomial k :=
  (Localization.awayLift (substitute k i) (X i) (by rw [substitute_self]; exact isUnit_one)).comp
    (algebraMap _ (Localization.Away (X i : MvPolynomial (Fin 2) k)))

theorem read_mk (n : ℕ) (p : S₀) (hp : p ∈ G₀ (n • (1 : ℕ))) :
    read k i (Away.mk G₀ (linear k i) n p hp) = substitute k i p := by
  have e : substitute k i (Tvar i) * 1 = 1 := by rw [substitute_self, one_mul]
  exact (Localization.awayLift_mk _ _ p 1 e n).trans (by rw [one_pow, mul_one])

theorem read_ratio : read k i (ratio k i) = Polynomial.X := by
  rw [ratio, read_mk, substitute_other]

theorem val_coeff (a : k) :
    (coeff k i a).val = algebraMap S₀ (Localization.Away (Tvar i)) (C a) := by
  change Localization.mk (C a) (1 : Submonoid.powers (Tvar i)) = _
  rw [Localization.mk_eq_mk', IsLocalization.mk'_one]

theorem read_coeff (a : k) : read k i (coeff k i a) = Polynomial.C a := by
  rw [read, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, val_coeff]
  exact (IsLocalization.Away.lift_eq _ _ _).trans (eval₂Hom_C _ _ _)

end

section
open HomogeneousLocalization
variable (i : Fin 2)
local notation "L" => Localization.Away (Tvar i)
local notation "ι₀" => algebraMap S₀ L

theorem ratio_mul :
    (ratio k i).val * ι₀ (Tvar i) = ι₀ (Tvar i.rev) := by
  rw [ratio, Away.val_mk, Localization.mk_eq_mk']
  have h := IsLocalization.mk'_spec L (Tvar i.rev)
    (⟨Tvar i ^ 1, by use 1⟩ : Submonoid.powers (Tvar i))
  simpa only [pow_one] using h

/-- Clear the denominator and apply homogeneous scaling to an arbitrary fraction. -/
theorem write_read (z : Chart k i) : write k i (read k i z) = z := by
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective G₀ (linear k i) z
  rw [read_mk, ext_iff_val, Away.val_mk, Localization.mk_eq_mk',
    IsLocalization.eq_mk'_iff_mul_eq]
  let φ := ((algebraMap (Chart k i) L).comp (write k i)).comp (substitute k i)
  have hc (a : k) : ι₀ (MvPolynomial.C a) = φ (MvPolynomial.C a) := by
    change _ = (write k i (substitute k i (MvPolynomial.C a))).val
    rw [substitute, MvPolynomial.eval₂Hom_C, write_C, val_coeff]
  have hx (j : Fin 2) : ι₀ (Tvar j) = φ (Tvar j) * ι₀ (Tvar i) := by
    change _ = (write k i (substitute k i (Tvar j))).val * _
    have cases : j = i ∨ j = i.rev := by fin_cases i <;> fin_cases j <;> decide
    rcases cases with rfl | rfl
    · rw [substitute_self, map_one, val_one, one_mul]
    · rw [substitute_other, write_X, ratio_mul]
  have h : p ∈ G₀ n := by simpa using hp
  change φ p * ι₀ (Tvar i ^ n) = ι₀ p
  rw [map_pow]
  exact (homogeneous_scale ι₀ φ (ι₀ (Tvar i)) hc hx p h).symm

theorem read_write (p : P₀) : read k i (write k i p) = p := by
  have e : (read k i).comp (write k i) = RingHom.id P₀ := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, write_C, read_coeff, RingHom.id_apply]
    · rw [RingHom.comp_apply, write_X, read_ratio, RingHom.id_apply]
  exact DFunLike.congr_fun e p

/-- The standard affine coordinate on either homogeneous localization. -/
def coordinate (k : Type u) [Field k] (j : Fin 2) : Chart k j ≃+* Polynomial k :=
  RingEquiv.ofRingHom (read k j) (write k j)
    (RingHom.ext (read_write j)) (RingHom.ext (write_read j))

end

section
open MvPolynomial
variable (k)

def ProjLine : Scheme.{u} := Proj G₀

abbrev patch (i : Fin 2) : (ProjLine k).Opens := Proj.basicOpen G₀ (Tvar i)

def affine (i : Fin 2) : (patch k i).toScheme ≅ A₀ :=
  Proj.basicOpenIsoSpec G₀ (Tvar i) (linear k i) Nat.one_pos ≪≫
    Scheme.Spec.mapIso (coordinate k i).toCommRingCatIso.symm.op

def onSections (i : Fin 2) : CommRingCat.of P₀ ≅ Γ(ProjLine k, patch k i) :=
  (coordinate k i).toCommRingCatIso.symm ≪≫
    Proj.basicOpenIsoAway G₀ (Tvar i) (linear k i) Nat.one_pos

/-- The polynomial generator as an actual section on the basic open. -/
theorem onSections_X (i : Fin 2) :
    (onSections k i).hom Polynomial.X = Proj.awayToSection G₀ (Tvar i) (ratio k i) :=
  congrArg (Proj.awayToSection G₀ (Tvar i)) (write_X k i)

def inclusion (i : Fin 2) : A₀ ⟶ ProjLine k :=
  (affine k i).inv ≫ (patch k i).ι

instance inclusion_open (i : Fin 2) : IsOpenImmersion (inclusion k i) :=
  IsOpenImmersion.comp _ _

theorem image (i : Fin 2) : (inclusion k i).opensRange = patch k i :=
  (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (patch k i).opensRange_ι

/-- Modulo the two variables every polynomial becomes its constant term. -/
theorem irrelevant :
    (HomogeneousIdeal.irrelevant G₀).toIdeal ≤ Ideal.span (Set.range Tvar) := by
  let I := Ideal.span (Set.range Tvar)
  let q := Ideal.Quotient.mk I
  have e : q = (q.comp C).comp constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      have hx : q (Tvar i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
      simp only [RingHom.comp_apply, constantCoeff_X, map_zero, hx]
  intro p hp
  have h : C (MvPolynomial.coeff 0 p) = (0 : S₀) := by
    rw [← homogeneousComponent_zero, ← decomposition.decompose'_apply]
    exact hp
  change p ∈ I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q p = 0
  rw [e, RingHom.comp_apply, RingHom.comp_apply, constantCoeff_eq, h, map_zero]

theorem covers : ⨆ i, patch k i = ⊤ :=
  Proj.iSup_basicOpen_eq_top G₀ Tvar (irrelevant k)

end

section
open HomogeneousLocalization
open LaurentPolynomial (T invert)
abbrev Joint (k : Type u) [Field k] :=
  Away (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.X 0 * MvPolynomial.X 1)
variable (k)

def first : Chart k 0 →+* Joint k :=
  awayMap (MvPolynomial.homogeneousSubmodule (Fin 2) k) (linear k 1) rfl

def second : Chart k 1 →+* Joint k :=
  awayMap (MvPolynomial.homogeneousSubmodule (Fin 2) k) (linear k 0) (mul_comm _ _)

local instance jointAlgebra : Algebra (Chart k 0) (Joint k) := (first k).toAlgebra

private theorem elem : Away.isLocalizationElem (linear k 0) (linear k 1) = ratio k 0 := by
  apply (ext_iff_val _ _).mpr
  simp only [Away.isLocalizationElem, ratio, Away.val_mk, pow_one]
  rfl

local instance jointLocalization : IsLocalization.Away (ratio k 0) (Joint k) := by
  rw [← elem k]
  exact Away.isLocalization_mul (linear k 0) (linear k 1) rfl one_ne_zero

private theorem powers : Submonoid.map (coordinate k 0).toMonoidHom
    (Submonoid.powers (ratio k 0)) = Submonoid.powers (Polynomial.X : Polynomial k) := by
  rw [Submonoid.map_powers]
  exact congrArg Submonoid.powers (read_ratio 0 (k := k))

/-- Identify the localization at the product using the first ratio as parameter. -/
def laurent : Joint k ≃+* LaurentPolynomial k :=
  IsLocalization.ringEquivOfRingEquiv (Joint k) (LaurentPolynomial k) (coordinate k 0) (powers k)

theorem laurent_first (p : Chart k 0) :
    laurent k (first k p) = (read k 0 p).toLaurent :=
  (IsLocalization.ringEquivOfRingEquiv_eq (S := Joint k) (Q := LaurentPolynomial k)
    (j := coordinate k 0) (powers k) p).trans (LaurentPolynomial.algebraMap_eq_toLaurent _)

/-- The two ratios multiply to one already in the homogeneous localization. -/
theorem units :
    first k (ratio k 0) * second k (ratio k 1) = 1 := by
  rw [first, second, ratio, ratio, awayMap_mk, awayMap_mk]
  apply (ext_iff_val _ _).mpr
  rw [val_mul, val_one, Away.val_mk, Away.val_mk, Localization.mk_mul]
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul, one_mul]
  apply congrArg
  change (Tvar (Fin.rev 0) * Tvar 1 ^ 1) * (Tvar (Fin.rev 1) * Tvar 0 ^ 1) =
    (Tvar 0 * Tvar 1) ^ 1 * (Tvar 0 * Tvar 1) ^ 1
  rw [show Fin.rev (0 : Fin 2) = 1 from rfl, show Fin.rev (1 : Fin 2) = 0 from rfl]
  ring

theorem laurent_second_X : laurent k (second k (ratio k 1)) = T (-1) := by
  have h := congrArg (laurent k) (units k)
  rw [map_mul, laurent_first, read_ratio, Polynomial.toLaurent_X, map_one] at h
  apply (LaurentPolynomial.isUnit_T (1 : ℤ) (R := k)).mul_right_inj.mp
  rw [h, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

theorem laurent_second (p : Chart k 1) :
    laurent k (second k p) = invert (read k 1 p).toLaurent := by
  have e : ((laurent k).toRingHom.comp (second k)).comp (write k 1) =
      (invert (R := k)).toAlgHom.toRingHom.comp Polynomial.toLaurent := by
    apply Polynomial.ringHom_ext
    · intro a
      change laurent k (second k (write k 1 (Polynomial.C a))) = invert (Polynomial.C a).toLaurent
      have h : second k (coeff k 1 a) = first k (coeff k 0 a) :=
        (awayMap_fromZeroRingHom G₀ (linear k 0) (mul_comm _ _) (constZero k a)).trans
          (awayMap_fromZeroRingHom G₀ (linear k 1) rfl (constZero k a)).symm
      rw [write_C, h, laurent_first, read_coeff, Polynomial.toLaurent_C, LaurentPolynomial.invert_C]
    · change laurent k (second k (write k 1 Polynomial.X)) = invert (Polynomial.X : P₀).toLaurent
      rw [write_X, laurent_second_X, Polynomial.toLaurent_X, LaurentPolynomial.invert_T]
  simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, write_read]
    using DFunLike.congr_fun e (read k 1 p)

end

section
open TwoChart
variable (k)

def plane (i : Fin 2) : Spec (.of (Chart k i)) ≅ A₀ :=
  Scheme.Spec.mapIso (coordinate k i).toCommRingCatIso.symm.op

def jointIso : (U₀).toScheme ≅ Spec (.of (Joint k)) :=
  (IsAffineOpen.Spec_basicOpen (R := .of P₀) (Polynomial.X : P₀)).isoSpec ≪≫
    Scheme.Spec.mapIso ((laurent k).trans (Overlap.scalars k).symm).toCommRingCatIso.op

/-- Compute the pullback along a map factoring through the product open. -/
theorem joint_coordinates (f : P₀ →+* Joint k) (p : P₀) :
    coordinates k ((jointIso k).hom ≫ Spec.map (CommRingCat.ofHom f)) p = laurent k (f p) := by
  let e := IsAffineOpen.Spec_basicOpen (R := .of P₀) (Polynomial.X : P₀)
  let a := CommRingCat.ofHom ((laurent k).trans (Overlap.scalars k).symm).toRingHom
  change coordinates k ((e.isoSpec.hom ≫ Spec.map a) ≫ Spec.map (CommRingCat.ofHom f)) p = _
  rw [Category.assoc, ← Spec.map_comp, coordinates, Scheme.comp_appTop, e.isoSpec_hom_appTop]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Scheme.ΓSpecIso_naturality,
    Iso.inv_hom_id_assoc]
  exact (Overlap.scalars k).apply_symm_apply _

theorem coordinates_ext {f g : (U₀).toScheme ⟶ A₀}
    (h : ∀ p, coordinates k f p = coordinates k g p) : f = g := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of P₀)).inv, ← cancel_mono (U₀).topIso.hom]
  apply ConcreteCategory.hom_ext
  intro p
  exact (Overlap.scalars k).injective (h p)

theorem first_leg :
    (jointIso k).hom ≫ Spec.map (CommRingCat.ofHom (first k)) ≫ (plane k 0).hom = (U₀).ι := by
  apply coordinates_ext
  intro p
  change coordinates k ((jointIso k).hom ≫ Spec.map (CommRingCat.ofHom (first k)) ≫
    Spec.map (CommRingCat.ofHom (write k 0))) p = _
  rw [← Spec.map_comp]
  change coordinates k ((jointIso k).hom ≫ Spec.map (CommRingCat.ofHom
    ((first k).comp (write k 0)))) p = _
  rw [joint_coordinates, RingHom.comp_apply, laurent_first, read_write]
  rw [← TwoChart.first k, first_polynomial]

theorem second_leg :
    (jointIso k).hom ≫ Spec.map (CommRingCat.ofHom (second k)) ≫ (plane k 1).hom =
      (Overlap.inversion k).hom ≫ (U₀).ι := by
  apply coordinates_ext
  intro p
  change coordinates k ((jointIso k).hom ≫ Spec.map (CommRingCat.ofHom (second k)) ≫
    Spec.map (CommRingCat.ofHom (write k 1))) p = _
  rw [← Spec.map_comp]
  change coordinates k ((jointIso k).hom ≫ Spec.map (CommRingCat.ofHom
    ((second k).comp (write k 1)))) p = _
  rw [joint_coordinates, RingHom.comp_apply, laurent_second, read_write]
  rw [← TwoChart.second k, second_polynomial]

end

section
variable (k)

private abbrev leg (i : Fin 2) := Proj.awayι G₀ (Tvar i) (linear k i) Nat.one_pos

/-- The actual intersection square, in the coordinates of the glued scheme. -/
theorem square : IsPullback (U₀).ι ((Overlap.inversion k).hom ≫ (U₀).ι)
    (inclusion k 0) (inclusion k 1) := by
  let d : pullback (leg k 0) (leg k 1) ≅ Spec (.of (Joint k)) :=
    Proj.pullbackAwayιIso G₀ (linear k 0) Nat.one_pos (linear k 1) Nat.one_pos rfl
  refine (IsPullback.of_hasPullback (leg k 0) (leg k 1)).of_iso
    (d ≪≫ (jointIso k).symm) (plane k 0) (plane k 1) (Iso.refl _) ?_ ?_ ?_ ?_
  · have e : d.hom ≫ Spec.map (CommRingCat.ofHom (first k)) = pullback.fst (leg k 0) (leg k 1) :=
      Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left G₀
        (linear k 0) Nat.one_pos (linear k 1) Nat.one_pos rfl
    rw [← e, Category.assoc, Iso.trans_hom, Category.assoc, ← first_leg k, Iso.symm_hom,
      Iso.inv_hom_id_assoc]
  · have e : d.hom ≫ Spec.map (CommRingCat.ofHom (second k)) = pullback.snd (leg k 0) (leg k 1) :=
      Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right G₀
        (linear k 0) Nat.one_pos (linear k 1) Nat.one_pos rfl
    rw [← e, Category.assoc, Iso.trans_hom, Category.assoc, ← second_leg k, Iso.symm_hom,
      Iso.inv_hom_id_assoc]
  · change leg k 0 ≫ 𝟙 _ = (plane k 0).hom ≫ (plane k 0).inv ≫ leg k 0
    rw [Category.comp_id, Iso.hom_inv_id_assoc]
  · change leg k 1 ≫ 𝟙 _ = (plane k 1).hom ≫ (plane k 1).inv ≫ leg k 1
    rw [Category.comp_id, Iso.hom_inv_id_assoc]

end

section
open TwoChart
/-- Two affine lines with the specified inversion pullback and covering property. -/
private structure Pair (k : Type u) [Field k] (Z : Scheme.{u}) where
  j : Side.{u} → (Spec (.of (Polynomial k)) ⟶ Z)
  opn : ∀ i, IsOpenImmersion (j i)
  hit : ∀ x : Z, ∃ i, x ∈ Set.range (j i).base
  sq : IsPullback (Overlap.punctured k).ι
    ((Overlap.inversion k).hom ≫ (Overlap.punctured k).ι) (j .zero) (j .infinity)

variable {Z Y : Scheme.{u}} (a : Pair k Z) (b : Pair k Y)

private def toCover : Z.OpenCover where
  J := Side.{u}
  obj _ := A₀
  map := a.j
  f x := (a.hit x).choose
  covers x := (a.hit x).choose_spec
  map_prop i := a.opn i

private theorem glue_ok (i j : Side.{u}) :
    pullback.fst (a.j i) (a.j j) ≫ b.j i = pullback.snd _ _ ≫ b.j j := by
  by_cases h : i = j
  · subst j
    letI := a.opn i
    rw [show pullback.fst (a.j i) (a.j i) = pullback.snd _ _ from
      (cancel_mono _).mp pullback.condition]
  have agree : pullback.fst (a.j .zero) (a.j .infinity) ≫ b.j .zero =
      pullback.snd _ _ ≫ b.j .infinity := by
    rw [← cancel_epi a.sq.isoPullback.hom, ← Category.assoc, ← Category.assoc,
      a.sq.isoPullback_hom_fst, a.sq.isoPullback_hom_snd]
    exact b.sq.w
  cases i <;> cases j
  · exact (h rfl).elim
  · exact agree
  · rw [← cancel_epi (pullbackSymmetry (a.j .zero) (a.j .infinity)).hom,
      pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc]
    exact agree.symm
  · exact (h rfl).elim

private def between : Z ⟶ Y := (toCover a).glueMorphisms b.j (glue_ok a b)

private theorem between_on (i : Side.{u}) : a.j i ≫ between a b = b.j i :=
  (toCover a).ι_glueMorphisms b.j (glue_ok a b) i

private theorem between_inverse : between a b ≫ between b a = 𝟙 Z := by
  apply (toCover a).hom_ext
  intro i
  change a.j i ≫ _ = a.j i ≫ _
  rw [← Category.assoc, between_on, between_on, Category.comp_id]

def index : Side.{u} → Fin 2
  | .zero => 0
  | .infinity => 1

variable (k)

private def source : Pair k (model k) :=
  ⟨chartMap k, chartMap_open k, chartMap_cover k, isPullback k⟩

private def target : Pair k (ProjLine k) where
  j i := inclusion k (index i)
  opn i := inclusion_open k _
  hit x := by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show x ∈ ⨆ i, patch k i from by rw [covers]; exact Set.mem_univ x)
    rw [← image k i] at hi
    fin_cases i
    · exact ⟨.zero, hi⟩
    · exact ⟨.infinity, hi⟩
  sq := square k

/-- The inversion-glued model is the Proj of the standard binary polynomial ring. -/
def comparison : model k ≅ ProjLine k where
  hom := between (source k) (target k)
  inv := between (target k) (source k)
  hom_inv_id := between_inverse _ _
  inv_hom_id := between_inverse _ _

theorem comparison_chart (i : Side.{u}) :
    chartMap k i ≫ (comparison k).hom = inclusion k (index i) :=
  between_on (source k) (target k) i

theorem inverse_chart (i : Side.{u}) :
    inclusion k (index i) ≫ (comparison k).inv = chartMap k i :=
  between_on (target k) (source k) i

end

section
open TwoChart
variable (k)

/-- Use the standard Proj structure map and the constants in degree zero. -/
def structureMap : ProjLine k ⟶ Spec (.of k) :=
  Proj.toSpecZero G₀ ≫ Spec.map (CommRingCat.ofHom (constZero k))

theorem inclusion_base (i : Fin 2) :
    inclusion k i ≫ structureMap k = Sections.chartBase k := by
  change ((plane k i).inv ≫ Proj.awayι G₀ (Tvar i) (linear k i) Nat.one_pos) ≫
    (Proj.toSpecZero G₀ ≫ Spec.map (CommRingCat.ofHom (constZero k))) = _
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (read k i)) ≫ Spec.map (CommRingCat.ofHom (coeff k i)) = _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (ConcreteCategory.hom_ext _ _ (fun a => read_coeff i a))

theorem comparison_base : (comparison k).hom ≫ structureMap k = Sections.base k := by
  apply (cover k).hom_ext
  intro i
  change chartMap k i ≫ _ = chartMap k i ≫ _
  rw [← Category.assoc, comparison_chart, inclusion_base, Sections.chartMap_base]

/-- The isomorphism over Spec k with its specified structure morphisms. -/
def overBase : Over.mk (Sections.base k) ≅ Over.mk (structureMap k) :=
  Over.isoMk (comparison k) (comparison_base k)

end

end
end GLC1.ProjectiveLine.Standard

/-!
## The sheaf of the graded shift S(n) on the two standard Proj opens

Use ordinary homogeneous fractions of weight n in the localization,
including negative weights. On D₊(Tᵢ) the basis is Tᵢⁿ. On D₊(T₀T₁)
both choices generate the same submodule. Their ratio determines the
gluing map uniquely. Match the associated sheaves in these frames and
compare the resulting pullback square with the original equalizer.
This is a construction on these opens, independent of any general
twisting-sheaf interface.
-/

namespace GLC1.ProjectiveLine.Shift
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 1200
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] MvPolynomial.gradedAlgebra
open Standard HomogeneousLocalization
variable {k : Type u} [Field k]
local notation "S₀" => MvPolynomial (Fin 2) k
local notation "G₀" => MvPolynomial.homogeneousSubmodule (Fin 2) k
local notation "Tvar" => (MvPolynomial.X : Fin 2 → S₀)
local notation "P₀" => Polynomial k
local notation "A₀" => Spec (CommRingCat.of (Polynomial k))
local notation "U₀" => Overlap.punctured k

section
variable {f : MvPolynomial (Fin 2) k} {d : ℕ}
local notation "L" => Localization.Away f
local notation "ι₀" => algebraMap S₀ L

/-- Degree zero of S(n) localized at f of degree d, with S(n)_j = S_{j+n}.
The equation is in the ordinary localization, so fractions have no chosen representative. -/
def Weight (f : S₀) (d : ℕ) (n : ℤ) (x : Localization.Away f) : Prop :=
  ∃ (a b : ℕ) (p : S₀), p ∈ G₀ a ∧ (a : ℤ) - ↑(b * d) = n ∧
    x * (algebraMap S₀ (Localization.Away f) f) ^ b = algebraMap S₀ (Localization.Away f) p

theorem weight_mul {m n : ℤ} {x y : L} (hx : Weight f d m x) (hy : Weight f d n y) :
    Weight f d (m+n) (x*y) := by
  obtain ⟨a, b, p, hp, rfl, ex⟩ := hx
  obtain ⟨c, e, q, hq, rfl, ey⟩ := hy
  refine ⟨a+c, b+e, p*q, SetLike.mul_mem_graded hp hq, ?_, ?_⟩
  · rw [add_mul, Nat.cast_add, Nat.cast_add]
    omega
  · rw [pow_add, mul_mul_mul_comm, ex, ey, map_mul]

theorem weight_zero (hf : f ∈ G₀ d) (x : L) :
    Weight f d 0 x ↔ ∃ z : Away G₀ f, z.val = x := by
  constructor
  · rintro ⟨a, b, p, hp, h, e⟩
    have h' : a = b • d := by rw [smul_eq_mul]; omega
    subst a
    refine ⟨Away.mk _ hf b p hp, ?_⟩
    rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
    change ι₀ p = x * ι₀ (f ^ b)
    rw [map_pow, e]
  · rintro ⟨z, rfl⟩
    obtain ⟨b, p, hp, rfl⟩ := Away.mk_surjective G₀ hf z
    refine ⟨b • d, b, p, hp, by rw [smul_eq_mul, sub_self], ?_⟩
    rw [Away.val_mk, Localization.mk_eq_mk', ← map_pow]
    exact IsLocalization.mk'_spec _ _ _

theorem weight_pow {m : ℤ} {x : L} (h : Weight f d m x) (a : ℕ) :
    Weight f d (a * m) (x ^ a) := by
  induction a with
  | zero =>
    rw [Nat.cast_zero, zero_mul, pow_zero]
    exact ⟨0, 0, 1, SetLike.one_mem_graded G₀, by simp, by simp⟩
  | succ a ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact weight_mul ih h

theorem frame_weight {g : S₀} {e : ℕ} (i : Fin 2) (hg : g ∈ G₀ e)
    (he : d = 1 + e) (h : f = Tvar i * g) (u : Lˣ) (hu : ↑u = ι₀ (Tvar i)) (n : ℤ) :
    Weight f d n ↑(u ^ n) := by
  have plus : Weight f d 1 u :=
    ⟨1, 0, Tvar i, linear k i, by simp, by simp [hu]⟩
  have minus : Weight f d (-1) ↑u⁻¹ := by
    refine ⟨e, 1, g, hg, by rw [one_mul]; omega, ?_⟩
    have heq : ι₀ f = (u : L) * ι₀ g := by rw [hu, ← map_mul, ← h]
    rw [pow_one, heq, ← mul_assoc, Units.inv_mul, one_mul]
  cases n with
  | ofNat a => simpa using weight_pow plus a
  | negSucc a =>
    rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    simpa using weight_pow minus (a+1)

end

section
variable {f : MvPolynomial (Fin 2) k} {d : ℕ}
local notation "L" => Localization.Away f
local notation "D" => Away G₀ f

def times (u : Lˣ) (n : ℤ) : D →ₗ[D] L where
  toFun z := z.val * ↑(u ^ n)
  map_add' x y := by rw [val_add, add_mul]
  map_smul' c z := by
    change (c * z).val * _ = c • (z.val * _)
    rw [Algebra.smul_def, HomogeneousLocalization.algebraMap_apply, val_mul, mul_assoc]

/-- The span of the chosen local frame inside the full localization. -/
def piece (u : Lˣ) (n : ℤ) : Submodule D L := LinearMap.range (times u n)

def basis (u : Lˣ) (n : ℤ) : D ≃ₗ[D] piece u n :=
  LinearEquiv.ofInjective (times u n) (by
    intro a b h
    exact (ext_iff_val a b).mpr ((u ^ n).mul_left_inj.mp h))

theorem basis_val (u : Lˣ) (n : ℤ) (z : D) :
    (basis u n z).val = z.val * ↑(u ^ n) := rfl

/-- The span is precisely the shifted localization, independent of the chosen degree-one unit. -/
theorem mem_piece (hf : f ∈ G₀ d) (u : Lˣ) (hu : ∀ n : ℤ, Weight f d n ↑(u ^ n))
    (n : ℤ) (x : L) : x ∈ piece u n ↔ Weight f d n x := by
  constructor
  · rintro ⟨z, rfl⟩
    simpa only [zero_add] using weight_mul ((weight_zero hf z.val).mpr ⟨z, rfl⟩) (hu n)
  · intro hx
    have hz := weight_mul hx (hu (-n))
    rw [add_neg_cancel] at hz
    obtain ⟨z, e⟩ := (weight_zero hf _).mp hz
    refine ⟨z, ?_⟩
    change z.val * ↑(u ^ n) = x
    rw [e, mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, mul_one]

theorem basis_product (u : Lˣ) (m n : ℤ) (a b : D) :
    (basis u m a).val * (basis u n b).val = (basis u (m+n) (a*b)).val := by
  simp only [basis_val, val_mul, zpow_add, Units.val_mul, mul_mul_mul_comm]

end

section
variable (k)
local notation "B" => Tvar 0 * Tvar 1
local notation "M" => Localization.Away (Tvar 0 * Tvar 1)
local notation "L" i => Localization.Away (Tvar i)

def generator (i : Fin 2) : (L i)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := L i) (Tvar i)).unit

/-- The polynomial chart at either variable. -/
theorem chart_piece (i : Fin 2) (n : ℤ) (x : L i) :
    x ∈ piece (generator k i) n ↔ Weight (Tvar i) 1 n x :=
  mem_piece (linear k i) _ (frame_weight i (SetLike.one_mem_graded G₀)
    rfl (mul_one _).symm _ rfl) n x

theorem factor (i : Fin 2) : B = Tvar i * Tvar i.rev := by
  fin_cases i
  · rfl
  · exact mul_comm _ _

def restrict (i : Fin 2) : (L i) →+* M :=
  Localization.awayLift (algebraMap S₀ M) (Tvar i)
    (isUnit_of_dvd_unit (map_dvd _ ⟨_, factor k i⟩) (IsLocalization.Away.algebraMap_isUnit _))

def common (i : Fin 2) : Mˣ := Units.map (restrict k i).toMonoidHom (generator k i)

theorem common_val (i : Fin 2) : ↑(common k i) = algebraMap S₀ M (Tvar i) :=
  IsLocalization.Away.lift_eq (Tvar i) (g := algebraMap S₀ M)
    (isUnit_of_dvd_unit (map_dvd _ ⟨_, factor k i⟩) (IsLocalization.Away.algebraMap_isUnit _)) _

/-- On the intersection the denominator has degree two. -/
theorem joint_piece (i : Fin 2) (n : ℤ) (x : M) :
    x ∈ piece (common k i) n ↔ Weight B 2 n x :=
  mem_piece (SetLike.mul_mem_graded (linear k 0) (linear k 1)) _
    (frame_weight i (linear k i.rev) rfl (factor k i) _ (common_val k i)) n x

def leg (i : Fin 2) : Chart k i →+* Joint k :=
  awayMap G₀ (linear k i.rev) (factor k i)

theorem restrict_val (i : Fin 2) (z : Chart k i) :
    restrict k i z.val = (leg k i z).val :=
  (val_awayMap G₀ (linear k i.rev) (factor k i) z).symm

theorem restrict_basis (i : Fin 2) (n : ℤ) (z : Chart k i) :
    restrict k i (basis (generator k i) n z).val =
      (basis (common k i) n (leg k i z)).val := by
  rw [basis_val, basis_val, map_mul, restrict_val, common, ← map_zpow, Units.coe_map]
  rfl

theorem restrict_mem (i j : Fin 2) (n : ℤ) (x : piece (generator k i) n) :
    restrict k i x.val ∈ piece (common k j) n := by
  obtain ⟨a, rfl⟩ := (basis (generator k i) n).surjective x
  rw [restrict_basis, joint_piece, ← joint_piece k i]
  exact Subtype.property _

end

section
open scoped TensorProduct
variable {f : MvPolynomial (Fin 2) k}
local notation "L" => Localization.Away f
local notation "D" => Away G₀ f

/-- Tensor comparison over the actual degree-zero ring. -/
def multiply (u : Lˣ) (m n : ℤ) :
    piece u m ⊗[D] piece u n ≃ₗ[D] piece u (m+n) :=
  TensorProduct.congr (basis u m).symm (basis u n).symm ≪≫ₗ
    TensorProduct.lid D D ≪≫ₗ basis u (m+n)

/-- On pure tensors the map multiplies ordinary localized fractions. -/
theorem multiply_val (u : Lˣ) (m n : ℤ) (a : piece u m) (b : piece u n) :
    (multiply u m n (a ⊗ₜ[D] b)).val = a.val * b.val := by
  obtain ⟨x, rfl⟩ := (basis u m).surjective a
  obtain ⟨y, rfl⟩ := (basis u n).surjective b
  rw [multiply, LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, TensorProduct.lid_tmul]
  exact (basis_product u m n x y).symm

variable (k)
def restriction (i j : Fin 2) (n : ℤ) (a : piece (generator k i) n) :
    piece (common k j) n :=
  ⟨restrict k i a.val, restrict_mem k i j n a⟩

theorem restriction_multiply (i j : Fin 2) (m n : ℤ)
    (a : piece (generator k i) m) (b : piece (generator k i) n) :
    restriction k i j (m+n) (multiply (generator k i) m n (a ⊗ₜ[Chart k i] b)) =
      multiply (common k j) m n
        (restriction k i j m a ⊗ₜ[Joint k] restriction k i j n b) := by
  apply Subtype.ext
  rw [multiply_val]
  change restrict k i (multiply (generator k i) m n _).val = _
  rw [multiply_val, map_mul]
  rfl

end

section
open LaurentPolynomial (T)
variable (k)
local notation "M" => Localization.Away (Tvar 0 * Tvar 1)

def power (n : ℤ) : Joint k := (laurent k).symm (T n)

theorem power_add (m n : ℤ) : power k (m+n) = power k m * power k n := by
  rw [power, LaurentPolynomial.T_add, map_mul]
  rfl

theorem power_one : power k 1 = first k (ratio k 0) := by
  apply (laurent k).injective
  rw [laurent_first, read_ratio, Polynomial.toLaurent_X, power, RingEquiv.apply_symm_apply]

theorem change_one : (power k 1).val * ↑(common k 0) = (common k 1 : M) := by
  have h := congrArg (restrict k 0) (ratio_mul 0 (k := k))
  rw [map_mul, restrict_val] at h
  rw [power_one, common_val k 1]
  exact h.trans (IsLocalization.Away.lift_eq (Tvar 0) (g := algebraMap S₀ M)
    (isUnit_of_dvd_unit (map_dvd _ ⟨_, factor k 0⟩) (IsLocalization.Away.algebraMap_isUnit _)) _)

/-- T₁ⁿ = Xⁿ T₀ⁿ for all integers, in the full localization. -/
theorem change (n : ℤ) : (power k n).val * ↑(common k 0 ^ n) = ↑(common k 1 ^ n) := by
  let P (r : ℤ) := (power k r).val * ↑(common k 0 ^ r) = ↑(common k 1 ^ r)
  have step (r : ℤ) : P (r+1) ↔ P r := by
    simp only [P, power_add, zpow_add, zpow_one, val_mul, Units.val_mul]
    rw [mul_mul_mul_comm, change_one, (common k 1).mul_left_inj]
  change P n
  refine Int.induction_on (p := P) n ?_ ?_ ?_
  · dsimp only [P]
    rw [power, LaurentPolynomial.T_zero, map_one, val_one, one_mul, zpow_zero, zpow_zero]
  · intro i h
    exact (step i).mpr h
  · intro i h
    apply (step (-↑i - 1)).mp
    rw [sub_add_cancel]
    exact h

theorem reverse_change (n : ℤ) : (power k (-n)).val * ↑(common k 1 ^ n) = ↑(common k 0 ^ n) := by
  rw [← change k n, ← mul_assoc, ← val_mul, ← power_add, neg_add_cancel, power,
    LaurentPolynomial.T_zero, map_one, val_one, one_mul]

theorem change_basis (n : ℤ) (a : Joint k) :
    (basis (common k 1) n a).val = (basis (common k 0) n (a * power k n)).val := by
  rw [basis_val, basis_val, val_mul, mul_assoc, change]

end

section
variable (k)
local notation "M" => Localization.Away (Tvar 0 * Tvar 1)

/-- The transition is characterized by a fraction identity in the common localization. -/
theorem change_iff (n : ℤ) (a : Joint k) :
    a.val * ↑(common k 0 ^ n) = (↑(common k 1 ^ n) : M) ↔ a = power k n := by
  rw [← change k n, (common k 0 ^ n).mul_left_inj, ← ext_iff_val]

theorem reverse_iff (n : ℤ) (a : Joint k) :
    a.val * ↑(common k 1 ^ n) = (↑(common k 0 ^ n) : M) ↔ a = power k (-n) := by
  rw [← reverse_change k n, (common k 1 ^ n).mul_left_inj, ← ext_iff_val]

theorem restriction_zero (n : ℤ) (z : Chart k 0) :
    restrict k 0 (basis (generator k 0) n z).val =
      (basis (common k 0) n (first k z)).val :=
  restrict_basis k 0 n z

theorem restriction_infinity (n : ℤ) (z : Chart k 1) :
    restrict k 1 (basis (generator k 1) n z).val =
      (basis (common k 0) n (second k z * power k n)).val :=
  (restrict_basis k 1 n z).trans (change_basis k n (second k z))

end

section
variable (k)

/-- A polynomial coefficient times its actual homogeneous generator. -/
def localValue (i : Fin 2) (n : ℤ) (p : P₀) : piece (generator k i) n :=
  basis (generator k i) n (write k i p)

def Matches (n : ℤ) (p q : P₀) : Prop :=
  restrict k 0 (localValue k 0 n p).val = restrict k 1 (localValue k 1 n q).val

theorem match_laurent (n : ℤ) (p q : P₀) :
    Matches k n p q ↔ p.toLaurent = LaurentPolynomial.invert q.toLaurent * LaurentPolynomial.T n := by
  unfold Matches localValue
  rw [restrict_basis, restrict_basis, change_basis, Subtype.val_inj, (basis _ _).injective.eq_iff]
  change first k (write k 0 p) = second k (write k 1 q) * power k n ↔ _
  rw [← (laurent k).injective.eq_iff, map_mul, laurent_first, laurent_second, read_write,
    read_write, power, RingEquiv.apply_symm_apply]

open TwoChart
theorem match_twist (n : ℤ) (p q : P₀) :
    Matches k n p q ↔
      Twist.numerator (Twist.projection k Side.zero) p =
        ((Twist.twist k n).change Side.infinity Side.zero).hom.val.app (op ⊤)
          (Twist.numerator (Twist.projection k Side.infinity) q) :=
  (match_laurent k n p q).trans (Twist.matching_iff k n p q).symm

/-- Equality of localized fractions is equivalent to unique gluing in the original sheaf. -/
theorem match_section (n : ℤ) (p q : P₀) :
    Matches k n p q ↔
      ∃! x : (Equalizer.sheaf k n).val.obj (op ⊤),
        (Equalizer.left k n).val.app (op ⊤) x = Equalizer.polynomial k Side.zero p ∧
        (Equalizer.right k n).val.app (op ⊤) x = Equalizer.polynomial k Side.infinity q :=
  (match_laurent k n p q).trans (Equalizer.global_iff k n p q).symm

end

section
open GLCSchemeModulePullback GLCSchemeModuleComposition
variable (k)
/-- Apply tilde over the homogeneous degree-zero chart ring. -/
def associated (i : Fin 2) (n : ℤ) : (Spec (.of (Chart k i))).Modules :=
  ModuleCat.tilde (ModuleCat.of (Chart k i) (piece (generator k i) n))

def onChart (i : Fin 2) (n : ℤ) : (A₀).Modules :=
  (pull (plane k i).inv).obj (associated k i n)

/-- Read the coefficient in the basis Tᵢⁿ after passing to polynomial coordinates. -/
def trivialize (i : Fin 2) (n : ℤ) : onChart k i n ≅ Twist.chartLine k :=
  pullFrame (M := ModuleCat.of (Chart k i) (piece (generator k i) n))
    (basis (generator k i) n).symm (plane k i).inv ≪≫
    (GLCAffineTildeUnit.frameIso (M := ModuleCat.of P₀ P₀) (LinearEquiv.refl P₀ P₀)).symm

theorem boundary_natural {Y W Z : Scheme.{u}} (j : Y ⟶ Z) (p : W ⟶ Y) (i : W ⟶ Z)
    (h : p ≫ j = i) {A B : Y.Modules} {C : W.Modules} (s : A ⟶ B) (t : (pull p).obj B ⟶ C) :
    Equalizer.boundary j p i h A C ((pull p).map s ≫ t) =
      (push j).map s ≫ Equalizer.boundary j p i h B C t := by
  rw [Equalizer.boundary, Equalizer.boundary, Adjunction.homEquiv_naturality_left,
    Functor.map_comp, Category.assoc]

end

section
open GLCSchemeModulePullback GLCSchemeModuleComposition
private def pushback {X Y : Scheme.{u}} (e : X ≅ Y) : push e.hom ⋙ push e.inv ≅ 𝟭 X.Modules :=
  (pushCompIso _ _).symm ≪≫ eqToIso (congrArg push e.hom_inv_id)

private def pushEquiv {X Y : Scheme.{u}} (e : X ≅ Y) : X.Modules ≌ Y.Modules :=
  CategoryTheory.Equivalence.mk (push e.hom) (push e.inv) (pushback e).symm (pushback e.symm)

def transport {X Y : Scheme.{u}} (e : X ≅ Y) :
    push e.hom ⋙ pull e.hom ≅ 𝟭 X.Modules :=
  isoWhiskerLeft (push e.hom)
    ((schemeAdj e.hom).leftAdjointUniq (pushEquiv e).symm.toAdjunction) ≪≫ pushback e

open TwoChart
variable (k)
theorem basic_leg (i : Side.{u}) :
    chartMap k i ≫ (overBase k).hom.left = inclusion k (index i) :=
  comparison_chart k i

def chartIdentification (i : Side.{u}) (n : ℤ) :
    (push (comparison k).hom).obj ((push (chartMap k i)).obj (onChart k (index i) n)) ≅
      (push (inclusion k (index i))).obj (onChart k (index i) n) :=
  (pushCompIso (chartMap k i) (comparison k).hom).symm.app _ ≪≫
    eqToIso (congrArg (fun f => (push f).obj (onChart k (index i) n)) (comparison_chart k i))

end

section
open TwoChart GLCSchemeModulePullback GLCSchemeModuleScalar
variable (k)
local notation "p₀" => Twist.projection k Side.zero
local notation "p₁" => Twist.projection k Side.infinity
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity

/-- The multiplier obtained by comparing the degree-n frames inside S[1/(T₀T₁)]. -/
def shiftSection (n : ℤ) : Γ((U₀).toScheme, ⊤) :=
  (Twist.coeff k).symm (laurent k (power k n))

theorem shiftSection_eq (n : ℤ) : shiftSection k n = Twist.power k n := by
  rw [shiftSection, power, RingEquiv.apply_symm_apply]
  rfl

theorem shiftSection_mul (m n : ℤ) :
    shiftSection k (m+n) = shiftSection k m * shiftSection k n := by
  rw [shiftSection, power_add, map_mul, map_mul]
  rfl

def comparisonMap (n : ℤ) : Twist.restricted k .infinity ⟶ Twist.restricted k .zero :=
  (Twist.trivial p₁).hom ≫ scalar (shiftSection k n) ≫ (Twist.trivial p₀).inv

theorem comparisonMap_eq (n : ℤ) :
    comparisonMap k n = ((Twist.twist k n).change .infinity .zero).hom := by
  rw [← cancel_mono (Twist.trivial p₀).hom, Twist.change_frame, comparisonMap, shiftSection_eq,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

def zeroArrow (n : ℤ) :
    (push j₀).obj (onChart k 0 n) ⟶ Equalizer.overlapPush k :=
  Equalizer.boundary j₀ p₀ (Equalizer.inclusion k) rfl _ _
    ((pull p₀).map (trivialize k 0 n).hom ≫ 𝟙 (Twist.restricted k .zero))

def infinityArrow (n : ℤ) :
    (push j₁).obj (onChart k 1 n) ⟶ Equalizer.overlapPush k :=
  Equalizer.boundary j₁ p₁ (Equalizer.inclusion k) (Twist.intersection k).w.symm _ _
    ((pull p₁).map (trivialize k 1 n).hom ≫ comparisonMap k n)

theorem zero_square (n : ℤ) : zeroArrow k n =
    (push j₀).map (trivialize k 0 n).hom ≫ Equalizer.fromZero k :=
  boundary_natural j₀ p₀ (Equalizer.inclusion k) rfl (trivialize k 0 n).hom (𝟙 (Twist.restricted k .zero))

theorem infinity_square (n : ℤ) : infinityArrow k n =
    (push j₁).map (trivialize k 1 n).hom ≫ Equalizer.fromInfinity k n := by
  rw [infinityArrow, comparisonMap_eq, boundary_natural]
  rfl

end

section
variable (k)
theorem joint_pull (a : Joint k) :
    Twist.coeff k (((Scheme.ΓSpecIso (.of (Joint k))).inv ≫ (jointIso k).hom.appTop) a) =
      laurent k a := by
  let e := IsAffineOpen.Spec_basicOpen (R := .of P₀) (Polynomial.X : P₀)
  let b := CommRingCat.ofHom ((laurent k).trans (Overlap.scalars k).symm).toRingHom
  change Overlap.scalars k (((Scheme.ΓSpecIso (.of (Joint k))).inv ≫
    (e.isoSpec.hom ≫ Spec.map b).appTop ≫ (U₀).topIso.hom) a) = _
  rw [Scheme.comp_appTop, e.isoSpec_hom_appTop]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Scheme.ΓSpecIso_naturality,
    Iso.inv_hom_id_assoc]
  exact (Overlap.scalars k).apply_symm_apply _

/-- The transition function is the pullback of the homogeneous localization element. -/
theorem shiftSection_pull (n : ℤ) :
    shiftSection k n =
      ((Scheme.ΓSpecIso (.of (Joint k))).inv ≫ (jointIso k).hom.appTop) (power k n) := by
  apply (Twist.coeff k).injective
  rw [shiftSection, RingEquiv.apply_symm_apply, joint_pull]

end

section
open GLCSchemeModulePullback GLCSchemeModuleComposition TwoChart
variable (k)
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity

private theorem switch {C : Type*} [Category C] {P X Y Z X' Y' : C}
    {f : P ⟶ X} {g : P ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (sq : IsPullback f g h i) (a : X ≅ X') (b : Y ≅ Y')
    {h' : X' ⟶ Z} {i' : Y' ⟶ Z} (ha : h' = a.inv ≫ h) (hb : i' = b.inv ≫ i) :
    IsPullback (f ≫ a.hom) (g ≫ b.hom) h' i' := by
  refine sq.of_iso (Iso.refl _) a b (Iso.refl _) (Category.id_comp _).symm
    (Category.id_comp _).symm ?_ ?_
  · rw [ha, Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id]
  · rw [hb, Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id]

def left (n : ℤ) := Equalizer.left k n ≫ (push j₀).map (trivialize k 0 n).inv
def right (n : ℤ) := Equalizer.right k n ≫ (push j₁).map (trivialize k 1 n).inv

theorem model_square (n : ℤ) :
    IsPullback (left k n) (right k n) (zeroArrow k n) (infinityArrow k n) :=
  switch (Equalizer.square k n) ((push j₀).mapIso (trivialize k 0 n)).symm
    ((push j₁).mapIso (trivialize k 1 n)).symm (zero_square k n) (infinity_square k n)

def zero (n : ℤ) := (chartIdentification k .zero n).inv ≫ (push (comparison k).hom).map (zeroArrow k n)
def infinity (n : ℤ) := (chartIdentification k .infinity n).inv ≫ (push (comparison k).hom).map (infinityArrow k n)

/-- A sheaf on Proj, using associated modules of the shifted pieces on its
two affine charts. The target of the matching maps uses the T₀ⁿ frame. -/
def sheaf (n : ℤ) : (ProjLine k).Modules := pullback (zero k n) (infinity k n)

theorem proj_square (n : ℤ) :
    IsPullback ((push (comparison k).hom).map (left k n) ≫ (chartIdentification k .zero n).hom)
      ((push (comparison k).hom).map (right k n) ≫ (chartIdentification k .infinity n).hom)
      (zero k n) (infinity k n) :=
  switch ((model_square k n).map (push (comparison k).hom)) (chartIdentification k .zero n)
    (chartIdentification k .infinity n) rfl rfl

/-- The two projections agree with the original projections after the indicated frame changes. -/
def direct (n : ℤ) : (push (comparison k).hom).obj (Equalizer.sheaf k n) ≅ sheaf k n :=
  (proj_square k n).isoPullback

theorem direct_zero (n : ℤ) :
    (direct k n).hom ≫ pullback.fst (zero k n) (infinity k n) =
      (push (comparison k).hom).map (left k n) ≫ (chartIdentification k .zero n).hom :=
  (proj_square k n).isoPullback_hom_fst

theorem direct_infinity (n : ℤ) :
    (direct k n).hom ≫ pullback.snd (zero k n) (infinity k n) =
      (push (comparison k).hom).map (right k n) ≫ (chartIdentification k .infinity n).hom :=
  (proj_square k n).isoPullback_hom_snd

/-- Pull back along the actual scheme comparison over Spec k. -/
def pullTwist (n : ℤ) :
    (pull (overBase k).hom.left).obj (sheaf k n) ≅ Equalizer.sheaf k n :=
  (pull (comparison k).hom).mapIso (direct k n).symm ≪≫
    (transport (comparison k)).app (Equalizer.sheaf k n)

end

section
open GLCSchemeModulePullback GLCSchemeModuleComposition TwoChart
private def pullRefl (X : Scheme.{u}) : pull (𝟙 X) ≅ 𝟭 X.Modules :=
  (schemeAdj (𝟙 X)).leftAdjointUniq (Adjunction.id.ofNatIsoRight (Iso.refl _))

private def compose {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (w : f ≫ g = h) (M : Z.Modules) : (pull h).obj M ≅ (pull f).obj ((pull g).obj M) :=
  eqToIso (congrArg (fun j => (pull j).obj M) w.symm) ≪≫ (pullCompIso f g).symm.app M

variable (k)
private def frame (n : ℤ) (i : Side.{u}) :
    (pull (chartMap k i)).obj (Equalizer.sheaf k n) ≅ Twist.chartLine k :=
  match i with
  | .zero => Charts.zeroIso k n
  | .infinity => Charts.infinityIso k n

def identify (n : ℤ) {M : (ProjLine k).Modules}
    (e : (pull (comparison k).hom).obj M ≅ Equalizer.sheaf k n) (i : Side.{u}) :
    (pull (inclusion k (index i))).obj M ≅ onChart k (index i) n :=
  compose _ _ _ (comparison_chart k i) M ≪≫
    (pull (chartMap k i)).mapIso e ≪≫ frame k n i ≪≫ (trivialize k (index i) n).symm

def basic (i : Fin 2) : Spec (.of (Chart k i)) ⟶ ProjLine k :=
  Proj.awayι G₀ (Tvar i) (linear k i) Nat.one_pos

theorem plane_basic (i : Fin 2) :
    (plane k i).hom ≫ inclusion k i = basic k i := by
  change (plane k i).hom ≫ (plane k i).inv ≫ basic k i = _
  rw [Iso.hom_inv_id_assoc]

def onBasic (n : ℤ) {M : (ProjLine k).Modules}
    (e : (pull (comparison k).hom).obj M ≅ Equalizer.sheaf k n) (i : Side.{u}) :
    (pull (basic k (index i))).obj M ≅ associated k (index i) n :=
  compose _ _ _ (plane_basic k (index i)) M ≪≫
    (pull (plane k (index i)).hom).mapIso (identify k n e i) ≪≫
    (compose _ _ _ (plane k (index i)).hom_inv_id (associated k (index i) n)).symm ≪≫
    (pullRefl _).app _

end

section
open GLCSchemeModulePullback TwoChart
variable (k)

/-- Restriction of the glued sheaf to the standard Proj affine basic open
in its degree-zero coordinates recovers the associated shifted module. -/
def basicIso (n : ℤ) (i : Side.{u}) :
    (pull (basic k (index i))).obj (sheaf k n) ≅ associated k (index i) n :=
  onBasic k n (pullTwist k n) i

end

end
end GLC1.ProjectiveLine.Shift
