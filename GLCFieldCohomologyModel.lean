import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A split model for complexes over a field

Choosing representatives linearly in every degree gives a chain inclusion
from the cohomology complex with zero differential to the original complex.
A projection and contracting homotopy give a homotopy equivalence with no
boundedness assumption. The choices are objectwise, not natural in the
original cochain complex.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex

set_option warningAsError true

universe u

namespace GLCFoundations

variable {k : Type u} [Field k]

private abbrev fieldComplex (k : Type u) [Field k] := CochainComplex (ModuleCat.{u} k) ℤ

local notation "Ch" => fieldComplex k

/-- The cochain complex with the given components and zero differential. -/
def zeroDifferentialComplex (V : ℤ → ModuleCat.{u} k) : Ch where
  X := V
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- Canonical identification of cohomology of a zero-differential complex. -/
noncomputable def zeroDifferentialHomologyIso (V : ℤ → ModuleCat.{u} k) (i : ℤ) :
    (zeroDifferentialComplex V).homology i ≅ V i :=
  ((zeroDifferentialComplex V).isoHomologyπ _ i rfl rfl).symm ≪≫
    (zeroDifferentialComplex V).iCyclesIso i _ rfl rfl

/-- A linear choice of cycles representing each cohomology class. -/
noncomputable def fieldCohomologySection (K : Ch) (i : ℤ) :
    K.homology i ⟶ K.cycles i := by
  letI : Projective (K.homology i) :=
    ModuleCat.projective_of_free (Basis.ofVectorSpace k (K.homology i))
  exact Projective.factorThru (𝟙 _) (K.homologyπ i)

@[reassoc (attr := simp)]
theorem fieldCohomologySection_π (K : Ch) (i : ℤ) :
    fieldCohomologySection K i ≫ K.homologyπ i = 𝟙 _ := by
  unfold fieldCohomologySection
  letI : Projective (K.homology i) :=
    ModuleCat.projective_of_free (Basis.ofVectorSpace k (K.homology i))
  exact Projective.factorThru_comp (𝟙 _) (K.homologyπ i)

/-- The chosen cycle representatives constitute a chain map. -/
noncomputable def fieldCohomologyModelMap (K : Ch) :
    zeroDifferentialComplex (fun i => K.homology i) ⟶ K where
  f i := fieldCohomologySection K i ≫ K.iCycles i
  comm' i j _ := by
    change _ ≫ K.d i j = 0 ≫ _
    rw [assoc, iCycles_d, comp_zero, zero_comp]

/-- The chosen chain map induces the canonical identification on cohomology. -/
theorem fieldCohomologyModelMap_homologyMap (K : Ch) (i : ℤ) :
    homologyMap (fieldCohomologyModelMap K) i =
      (zeroDifferentialHomologyIso (fun j => K.homology j) i).hom := by
  let S := zeroDifferentialComplex (fun i => K.homology i)
  have hc : cyclesMap (fieldCohomologyModelMap K) i =
      S.iCycles i ≫ fieldCohomologySection K i := by
    apply (cancel_mono (K.iCycles i)).mp
    rw [cyclesMap_i, assoc]
    rfl
  apply (cancel_epi (S.homologyπ i)).mp
  rw [homologyπ_naturality, hc, assoc, fieldCohomologySection_π]
  change S.iCycles i ≫ 𝟙 (S.X i) = S.homologyπ i ≫ ((S.isoHomologyπ _ i rfl rfl).inv ≫ S.iCycles i)
  rw [comp_id, isoHomologyπ_hom_inv_id_assoc]

/-- The chosen comparison is a quasi-isomorphism, with no boundedness hypothesis. -/
theorem fieldCohomologyModelMap_quasiIso (K : Ch) :
    QuasiIso (fieldCohomologyModelMap K) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap, fieldCohomologyModelMap_homologyMap]
  infer_instance

private theorem existsFieldCyclesRetraction (K : Ch) (i : ℤ) :
    ∃ r : K.X i ⟶ K.cycles i, K.iCycles i ≫ r = 𝟙 _ := by
  have hi : Function.Injective (K.iCycles i).hom :=
    (ModuleCat.mono_iff_injective (K.iCycles i)).mp inferInstance
  obtain ⟨r, hr⟩ := (K.iCycles i).hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨ModuleCat.ofHom r, ModuleCat.hom_ext hr⟩

/-- An objectwise retraction onto the cycles of a complex over a field. -/
noncomputable def fieldCyclesRetraction (K : Ch) (i : ℤ) : K.X i ⟶ K.cycles i :=
  Classical.choose (existsFieldCyclesRetraction K i)

@[reassoc (attr := simp)]
theorem fieldCyclesRetraction_comp (K : Ch) (i : ℤ) :
    K.iCycles i ≫ fieldCyclesRetraction K i = 𝟙 _ :=
  Classical.choose_spec (existsFieldCyclesRetraction K i)

/-- Projection onto the cohomology model, killing all boundaries. -/
noncomputable def fieldCohomologyModelProjection (K : Ch) :
    K ⟶ zeroDifferentialComplex (fun i => K.homology i) where
  f i := fieldCyclesRetraction K i ≫ K.homologyπ i
  comm' i j _ := by
    change _ ≫ 0 = K.d i j ≫ _
    rw [comp_zero, ← toCycles_i K i j, assoc, fieldCyclesRetraction_comp_assoc,
      toCycles_comp_homologyπ]

/-- The cohomology model is a strict chain retract of the original complex. -/
theorem fieldCohomologyModelMap_projection (K : Ch) :
    fieldCohomologyModelMap K ≫ fieldCohomologyModelProjection K = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext i
  change (_ ≫ K.iCycles i) ≫ _ ≫ K.homologyπ i = _
  rw [assoc, fieldCyclesRetraction_comp_assoc, fieldCohomologySection_π]
  rfl

private noncomputable def fieldCyclesComplement (K : Ch) (i : ℤ) : K.X i ⟶ K.X i :=
  𝟙 _ - fieldCyclesRetraction K i ≫ K.iCycles i

private theorem fieldCyclesComplement_d (K : Ch) (i j : ℤ) :
    fieldCyclesComplement K i ≫ K.d i j = K.d i j := by
  simp [fieldCyclesComplement, Preadditive.sub_comp]

private theorem fieldCyclesComplement_r (K : Ch) (i : ℤ) :
    fieldCyclesComplement K i ≫ fieldCyclesRetraction K i = 0 := by
  simp [fieldCyclesComplement, Preadditive.sub_comp]

private noncomputable def fieldBoundarySC (K : Ch) (i j : ℤ) : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (K.toCycles j i) (K.homologyπ i)
    (K.toCycles_comp_homologyπ _ _)

private theorem fieldBoundarySC_exact (K : Ch) (i j : ℤ)
    (h : (ComplexShape.up ℤ).prev i = j) : (fieldBoundarySC K i j).Exact :=
  (fieldBoundarySC K i j).exact_of_g_is_cokernel (K.homologyIsCokernel j i h)

private noncomputable def fieldBoundaryProjection (K : Ch) (i : ℤ) :
    K.X i ⟶ K.cycles i :=
  fieldCyclesRetraction K i -
    fieldCyclesRetraction K i ≫ K.homologyπ i ≫ fieldCohomologySection K i

private theorem fieldBoundaryProjection_π (K : Ch) (i : ℤ) :
    fieldBoundaryProjection K i ≫ K.homologyπ i = 0 := by
  simp [fieldBoundaryProjection, Preadditive.sub_comp]

private noncomputable def fieldBoundaryLift (K : Ch) (i j : ℤ)
    (h : (ComplexShape.up ℤ).prev i = j) :
    K.X i ⟶ K.X j := by
  letI : Projective (K.X i) := ModuleCat.projective_of_free (Basis.ofVectorSpace k (K.X i))
  exact (fieldBoundarySC_exact K i j h).liftFromProjective
    (fieldBoundaryProjection K i) (fieldBoundaryProjection_π K i)

private theorem fieldBoundaryLift_toCycles (K : Ch) (i j : ℤ)
    (h : (ComplexShape.up ℤ).prev i = j) :
    fieldBoundaryLift K i j h ≫ K.toCycles j i =
      fieldBoundaryProjection K i := by
  letI : Projective (K.X i) := ModuleCat.projective_of_free (Basis.ofVectorSpace k (K.X i))
  exact (fieldBoundarySC_exact K i j h).liftFromProjective_comp
    (fieldBoundaryProjection K i) (fieldBoundaryProjection_π K i)

private noncomputable def fieldContraction (K : Ch) (i j : ℤ)
    (h : (ComplexShape.up ℤ).prev i = j) :
    K.X i ⟶ K.X j :=
  fieldBoundaryLift K i j h ≫ fieldCyclesComplement K j

private theorem fieldContraction_d (K : Ch) (i j : ℤ)
    (h : (ComplexShape.up ℤ).prev i = j) :
    fieldContraction K i j h ≫ K.d j i =
      fieldBoundaryProjection K i ≫ K.iCycles i := by
  rw [fieldContraction, assoc, fieldCyclesComplement_d,
    ← toCycles_i K, ← assoc, fieldBoundaryLift_toCycles]

private theorem fieldContraction_r (K : Ch) (i j : ℤ)
    (h : (ComplexShape.up ℤ).prev i = j) :
    fieldContraction K i j h ≫ fieldCyclesRetraction K j = 0 := by
  simp [fieldContraction, fieldCyclesComplement_r]

/-- If two maps into degree `i` agree after the differential and the
retraction onto cycles, their difference factors through cycles and is zero. -/
private theorem fieldCycles_jointlyDetect {K : Ch} {A : ModuleCat.{u} k}
    {i j : ℤ} (hij : (ComplexShape.up ℤ).next i = j) {f g : A ⟶ K.X i}
    (hd : f ≫ K.d i j = g ≫ K.d i j)
    (hr : f ≫ fieldCyclesRetraction K i = g ≫ fieldCyclesRetraction K i) : f = g := by
  have hzd : (f - g) ≫ K.d i j = 0 := by rw [Preadditive.sub_comp, hd, sub_self]
  have hz : K.liftCycles (f - g) j hij hzd = 0 := by
    rw [← comp_id (K.liftCycles (f - g) j hij hzd),
      ← fieldCyclesRetraction_comp K i, ← assoc, liftCycles_i,
      Preadditive.sub_comp, hr, sub_self]
  have h := K.liftCycles_i (f - g) j hij hzd
  rw [hz, zero_comp] at h
  exact sub_eq_zero.mp h.symm

private theorem d_fieldContraction (K : Ch) (i j : ℤ)
    (hn : (ComplexShape.up ℤ).next i = j) (hp : (ComplexShape.up ℤ).prev j = i) :
    K.d i j ≫ fieldContraction K j i hp = fieldCyclesComplement K i := by
  apply fieldCycles_jointlyDetect hn
  · rw [assoc, fieldContraction_d, fieldCyclesComplement_d, ← assoc]
    have h : K.d i j ≫ fieldCyclesRetraction K j = K.toCycles i j := by
      calc
        _ = (K.toCycles i j ≫ K.iCycles j) ≫ fieldCyclesRetraction K j :=
          congrArg (fun a => a ≫ fieldCyclesRetraction K j) (toCycles_i K i j).symm
        _ = _ := by rw [assoc, fieldCyclesRetraction_comp, comp_id]
    rw [fieldBoundaryProjection, Preadditive.comp_sub, ← assoc, h,
      toCycles_comp_homologyπ_assoc, zero_comp, sub_zero, toCycles_i]
  · rw [assoc, fieldContraction_r, comp_zero, fieldCyclesComplement_r]

/-- Projection to the split model followed by its inclusion is homotopic
to the identity on the original complex. -/
noncomputable def fieldCohomologyModelHomotopy (K : Ch) :
    Homotopy (𝟙 K) (fieldCohomologyModelProjection K ≫ fieldCohomologyModelMap K) where
  hom i j := if h : (ComplexShape.up ℤ).prev i = j then fieldContraction K i j h else 0
  zero i j h := by
    by_cases he : (ComplexShape.up ℤ).prev i = j
    · exfalso
      apply h
      subst j
      simp [ComplexShape.up_Rel]
    · exact dif_neg he
  comm i := by
    have hn : (ComplexShape.up ℤ).Rel i (i + 1) := by simp
    have hp : (ComplexShape.up ℤ).prev (i + 1) = i := (ComplexShape.up ℤ).prev_eq' hn
    rw [dNext_eq _ hn]
    simp only [dif_pos hp, prevD, AddMonoidHom.mk'_apply]
    rw [dif_pos True.intro]
    rw [d_fieldContraction K i (i + 1) ((ComplexShape.up ℤ).next_eq' hn) hp,
      fieldContraction_d]
    change 𝟙 _ = fieldCyclesComplement K i + fieldBoundaryProjection K i ≫ K.iCycles i +
      (fieldCyclesRetraction K i ≫ K.homologyπ i) ≫
        fieldCohomologySection K i ≫ K.iCycles i
    simp only [fieldCyclesComplement, fieldBoundaryProjection, Preadditive.sub_comp, assoc]
    abel

/-- The comparison strengthens to a homotopy equivalence of unbounded
cochain complexes; no claim of natural choices or stable localization is made. -/
noncomputable def fieldCohomologyModelHomotopyEquiv (K : Ch) :
    HomotopyEquiv (zeroDifferentialComplex (fun i => K.homology i)) K where
  hom := fieldCohomologyModelMap K
  inv := fieldCohomologyModelProjection K
  homotopyHomInvId := Homotopy.ofEq (fieldCohomologyModelMap_projection K)
  homotopyInvHomId := (fieldCohomologyModelHomotopy K).symm

/-- Over a field every acyclic cochain complex, even unbounded, is contractible. -/
noncomputable def fieldAcyclicContraction (K : Ch) (h : K.Acyclic) :
    Homotopy (𝟙 K) 0 := by
  refine (fieldCohomologyModelHomotopy K).trans (Homotopy.ofEq ?_)
  apply HomologicalComplex.Hom.ext
  funext i
  change (fieldCyclesRetraction K i ≫ K.homologyπ i) ≫ _ = 0
  have hz := (exactAt_iff_isZero_homology K i).mp (h i)
  rw [hz.eq_of_tgt (K.homologyπ i) 0, comp_zero, zero_comp]

/-- Objectwise split model in the ordinary derived category. -/
noncomputable def fieldDerivedCohomologyModelIso
    [HasDerivedCategory.{u} (ModuleCat.{u} k)] (K : Ch) :
    DerivedCategory.Q.obj (zeroDifferentialComplex (fun i => K.homology i)) ≅
      DerivedCategory.Q.obj K := by
  haveI := fieldCohomologyModelMap_quasiIso K
  exact asIso (DerivedCategory.Q.map (fieldCohomologyModelMap K))

end GLCFoundations
