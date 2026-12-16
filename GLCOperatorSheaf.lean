import GLCPrincipalGluing
import GLC1TorusAssociated
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# The order filtration on the affine line

Use the finite product of the structure sheaf for the coefficient functions.
Every open on this affine line is principal, so sections can be interpreted
as bounded operators on the ring of functions on every open.
-/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
namespace GLCOperatorSheaf
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open GLCPrincipal
variable (k : Type u) [Field k]

abbrev line := Spec (CommRingCat.of (Polynomial k))
abbrev Domain := Opens (PrimeSpectrum (Polynomial k))

/-- The actual structure-module sheaf, with one coordinate per derivative power. -/
def level (n : ℕ) : (line k).Modules :=
  GLC1.Torus.coordinateSheaf (line k).sheaf (ULift.{u} (Fin (n+1)))

abbrev Functions (U : Domain k) :=
  (Spec.structureSheaf (Polynomial k)).val.obj (op U)

abbrev Sections (U : Domain k) (n : ℕ) := (level k n).val.obj (op U)

variable (U V : Domain k)

/-- Every open of Spec k[X] is principal, including the empty open. -/
theorem exists_basic : ∃ g : Polynomial k, PrimeSpectrum.basicOpen g = U := by
  obtain ⟨I,hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp U.isOpen.isClosed_compl
  refine ⟨Submodule.IsPrincipal.generator I, Opens.ext ?_⟩
  rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl,
    ← PrimeSpectrum.zeroLocus_span, Ideal.span_singleton_generator, ← hI, compl_compl]

def equation : Polynomial k := (exists_basic k U).choose

theorem basic_equation : PrimeSpectrum.basicOpen (equation k U) = U :=
  (exists_basic k U).choose_spec

scoped instance openLocalization : IsLocalization.Away (equation k U) (Functions k U) := by
  have h (g : Polynomial k) (he : PrimeSpectrum.basicOpen g = U) :
      IsLocalization.Away g (Functions k U) := by
    rw [← he]
    infer_instance
  exact h _ (basic_equation k U)

scoped instance baseAlgebra : Algebra k (Functions k U) :=
  ((algebraMap (Polynomial k) (Functions k U)).comp (algebraMap k (Polynomial k))).toAlgebra

scoped instance baseTower : IsScalarTower k (Polynomial k) (Functions k U) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

scoped instance sectionModule (n : ℕ) : Module k (Sections k U n) :=
  Module.compHom (Sections k U n) (algebraMap k (Functions k U))

/-- The actual structure sheaf restriction, over the polynomial ring. -/
def res (i : V ⟶ U) : Functions k U →ₐ[Polynomial k] Functions k V where
  toRingHom := ((Spec.structureSheaf (Polynomial k)).val.map i.op).hom
  commutes' p := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (StructureSheaf.toOpen_res (Polynomial k) U V i)) p

/-- Restrict a section using the map of the module sheaf. -/
def sectionRes (i : V ⟶ U) {n : ℕ} (s : Sections k U n) : Sections k V n :=
  (level k n).val.map i.op s

def coordinates (n : ℕ) : Sections k U n ≃ₗ[k] (Fin (n+1) → Functions k U) where
  toFun s j := s ⟨j⟩
  invFun c j := c j.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinates_res (i : V ⟶ U) {n : ℕ} (s : Sections k U n) (j : Fin (n+1)) :
    coordinates k V n (sectionRes k U V i s) j = res k U V i (coordinates k U n s j) := rfl

variable [CharZero k]

/-- Sections are the actual operators of order at most n on the functions of U. -/
def operator (n : ℕ) : Sections k U n ≃ₗ[k] orderLe k (Functions k U) n :=
  (coordinates k U n).trans (coeffEquiv k _ (equation k U) n).symm

theorem operator_coeff {n : ℕ} (s : Sections k U n) (j : Fin (n+1)) :
    coeff k _ (operator k U n s).val j.val = coordinates k U n s j :=
  congrFun ((coeffEquiv k _ (equation k U) n).apply_symm_apply _) j

theorem operator_res (i : V ⟶ U) {n : ℕ} (s : Sections k U n) :
    operator k V n (sectionRes k U V i s) =
      boundMap k _ (equation k U) _ (equation k V) (res k U V i) n (operator k U n s) := by
  apply coeff_ext k _ (equation k V)
  intro j
  rw [operator_coeff, coeff_boundMap, operator_coeff, coordinates_res]

theorem operator_res_apply (i : V ⟶ U) {n : ℕ} (s : Sections k U n) (p : Functions k U) :
    (operator k V n (sectionRes k U V i s)).val (res k U V i p) =
      res k U V i ((operator k U n s).val p) := by
  rw [operator_res, boundMap_apply]

omit [CharZero k] in
private theorem moment_mult (a : Functions k U) (F : Op k (Functions k U)) (j : ℕ) :
    moment k _ j (mult k _ a * F) = a * moment k _ j F := by
  induction j generalizing F with
  | zero => rw [moment_zero, moment_zero, Module.End.mul_apply, mult_apply]
  | succ j ih =>
    rw [moment_succ, comm_mul, (order_zero k _ _).mp (mult_order_zero k _ _),
      zero_mul, zero_add, ih, moment_succ]

/-- The O-module action is left multiplication on the output of an operator. -/
theorem operator_smul (a : Functions k U) {n : ℕ} (s : Sections k U n) :
    (operator k U n (a • s)).val = mult k _ a * (operator k U n s).val := by
  have hm := order_mul k _ (mult_order_zero k _ a) (operator k U n s).property
  rw [zero_add] at hm
  suffices operator k U n (a • s) = ⟨_,hm⟩ from congrArg Subtype.val this
  apply coeff_ext k _ (equation k U)
  intro j
  rw [operator_coeff]
  change a * coordinates k U n s j = coeff k _ (mult k _ a * (operator k U n s).val) j.val
  rw [← operator_coeff, coeff, coeff, moment_mult, mul_smul_comm]

/-- Composition has order bounded by the sum of the two bounds. -/
def compose {i j : ℕ} (s : Sections k U i) (t : Sections k U j) : Sections k U (i+j) :=
  (operator k U _).symm (composeBound k _ (operator k U i s) (operator k U j t))

theorem operator_compose {i j : ℕ} (s : Sections k U i) (t : Sections k U j) :
    operator k U (i+j) (compose k U s t) =
      composeBound k _ (operator k U i s) (operator k U j t) :=
  LinearEquiv.apply_symm_apply _ _

theorem compose_apply {i j : ℕ} (s : Sections k U i) (t : Sections k U j) (p : Functions k U) :
    (operator k U (i+j) (compose k U s t)).val p =
      (operator k U i s).val ((operator k U j t).val p) := by
  rw [operator_compose]
  rfl

theorem compose_res (f : V ⟶ U) {i j : ℕ} (s : Sections k U i) (t : Sections k U j) :
    sectionRes k U V f (compose k U s t) =
      compose k V (sectionRes k U V f s) (sectionRes k U V f t) := by
  apply (operator k V (i+j)).injective
  rw [operator_res, operator_compose, operator_compose, operator_res, operator_res,
    boundMap_compose]

/-- The map in the filtration leaves the underlying endomorphism unchanged. -/
def raise {i j : ℕ} (h : i ≤ j) : Sections k U i →ₗ[k] Sections k U j :=
  (operator k U j).symm.toLinearMap.comp
    ((Submodule.inclusion (order_mono k _ h)).comp (operator k U i).toLinearMap)

theorem operator_raise {i j : ℕ} (h : i ≤ j) (s : Sections k U i) :
    (operator k U j (raise k U h s)).val = (operator k U i s).val := by
  simp only [raise, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

theorem raise_res (f : V ⟶ U) {i j : ℕ} (h : i ≤ j) (s : Sections k U i) :
    sectionRes k U V f (raise k U h s) = raise k V h (sectionRes k U V f s) := by
  apply (operator k V j).injective
  apply Subtype.ext
  rw [operator_raise, operator_res, operator_res]
  have he : forgetBound k _ (operator k U j (raise k U h s)) =
      forgetBound k _ (operator k U i s) := Subtype.ext (operator_raise k U h s)
  exact congrArg (fun F => (transition k _ (equation k U) _ (equation k V)
    (res k U V f) F).val) he

theorem raise_smul {i j : ℕ} (h : i ≤ j) (a : Functions k U) (s : Sections k U i) :
    raise k U h (a • s) = a • raise k U h s := by
  apply (operator k U j).injective
  apply Subtype.ext
  rw [operator_raise, operator_smul, operator_smul, operator_raise]

/-- The filtration maps as actual morphisms of structure-sheaf modules. -/
def inclusion {i j : ℕ} (h : i ≤ j) : level k i ⟶ level k j where
  val :=
    { app := fun W => ModuleCat.ofHom
        { toFun := raise k W.unop h
          map_add' := map_add _
          map_smul' := raise_smul k W.unop h }
      naturality := by
        intro W Z f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        exact (raise_res k W.unop Z.unop f.unop h s).symm }

theorem section_ext {n : ℕ} {s t : Sections k U n}
    (h : ∀ p, (operator k U n s).val p = (operator k U n t).val p) : s = t :=
  (operator k U n).injective (Subtype.ext (LinearMap.ext h))

/-- Composition is k-bilinear, with the order bounds added. -/
def multiplication (i j : ℕ) :
    Sections k U i →ₗ[k] Sections k U j →ₗ[k] Sections k U (i+j) := by
  refine LinearMap.mk₂ k (compose k U) ?_ ?_ ?_ ?_
  · intro s t u
    apply section_ext
    intro p
    rw [compose_apply, map_add, map_add]
    change _ = (operator k U _ (compose k U s u)).val p +
      (operator k U _ (compose k U t u)).val p
    rw [compose_apply, compose_apply]
    rfl
  · intro c s t
    apply section_ext
    intro p
    rw [compose_apply, map_smul, map_smul]
    change _ = c • (operator k U _ (compose k U s t)).val p
    rw [compose_apply]
    rfl
  · intro s t u
    apply section_ext
    intro p
    rw [compose_apply, map_add, map_add]
    change (operator k U i s).val ((operator k U j t).val p + (operator k U j u).val p) =
      (operator k U _ (compose k U s t)).val p + (operator k U _ (compose k U s u)).val p
    rw [map_add, compose_apply, compose_apply]
  · intro c s t
    apply section_ext
    intro p
    rw [compose_apply, map_smul, map_smul]
    change (operator k U i s).val (c • (operator k U j t).val p) =
      c • (operator k U _ (compose k U s t)).val p
    rw [map_smul, compose_apply]

theorem multiplication_res (f : V ⟶ U) (i j : ℕ) (s : Sections k U i) (t : Sections k U j) :
    sectionRes k U V f (multiplication k U i j s t) =
      multiplication k V i j (sectionRes k U V f s) (sectionRes k U V f t) :=
  compose_res k U V f s t

end
end GLCOperatorSheaf
