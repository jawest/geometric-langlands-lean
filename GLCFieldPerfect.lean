import GLCFieldCohomologyModel
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Perfect objects of the ordinary derived category over a field

A bounded finite-dimensional cohomology grading characterizes objects
with bounded finite-dimensional representatives. The split model also
gives a representative consisting of explicit finite free terms with
zero differentials. This is an ordinary derived-category statement.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex

set_option warningAsError true

universe u

namespace GLCFoundations

variable {k : Type u} [Field k]

private abbrev fieldCh (k : Type u) [Field k] := CochainComplex (ModuleCat.{u} k) ℤ
private abbrev fieldD (k : Type u) [Field k] [HasDerivedCategory.{u} (ModuleCat.{u} k)] :=
  DerivedCategory (ModuleCat.{u} k)

local notation "Ch" => fieldCh k
local notation "D" => fieldD k

/-- Each vector space is finite-dimensional, with zero terms outside a finite interval. -/
def BoundedFiniteFieldGrading (V : ℤ → ModuleCat.{u} k) : Prop :=
  (∀ i, FiniteDimensional k (V i)) ∧
    ∃ lo hi : ℤ, ∀ i : ℤ, i < lo ∨ hi < i → IsZero (V i)

/-- The condition only depends on the graded object up to a componentwise isomorphism. -/
theorem boundedFiniteFieldGrading_congr {V W : ℤ → ModuleCat.{u} k}
    (e : ∀ i, V i ≅ W i) :
    BoundedFiniteFieldGrading V ↔ BoundedFiniteFieldGrading W := by
  have transport {A B : ℤ → ModuleCat.{u} k} (z : ∀ i, A i ≅ B i)
      (h : BoundedFiniteFieldGrading A) : BoundedFiniteFieldGrading B := by
    obtain ⟨hf, lo, hi, hz⟩ := h
    refine ⟨fun i => ?_, lo, hi, fun i hi' => (hz i hi').of_iso (z i).symm⟩
    letI : FiniteDimensional k (A i) := hf i
    exact FiniteDimensional.of_surjective (z i).toLinearEquiv.toLinearMap
      (z i).toLinearEquiv.surjective
  exact ⟨transport e, transport (fun i => (e i).symm)⟩

/-- A complex with bounded finite-dimensional terms has bounded finite-dimensional cohomology. -/
theorem boundedFiniteFieldCohomology (K : Ch) (h : BoundedFiniteFieldGrading K.X) :
    BoundedFiniteFieldGrading (fun i => K.homology i) := by
  obtain ⟨hf, lo, hi, hz⟩ := h
  refine ⟨fun i => ?_, lo, hi, fun i hi' => ?_⟩
  · letI : FiniteDimensional k (K.X i) := hf i
    letI : FiniteDimensional k (K.cycles i) := FiniteDimensional.of_injective (K.iCycles i).hom
      ((ModuleCat.mono_iff_injective (K.iCycles i)).mp inferInstance)
    exact FiniteDimensional.of_surjective (K.homologyπ i).hom
      ((ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance)
  · apply (exactAt_iff_isZero_homology K i).mp
    exact ShortComplex.exact_of_isZero_X₂ _ (hz i hi')

/-- The split complex of explicitly finite free modules of prescribed degreewise ranks. -/
def fieldRankComplex (k : Type u) [Field k] (r : ℤ → ℕ) : fieldCh k :=
  zeroDifferentialComplex (fun i => ModuleCat.of k (Fin (r i) → k))

private theorem fieldSubsingletonOfIsZero {V : ModuleCat.{u} k} (h : IsZero V) :
    Subsingleton V := by
  have hh : (𝟙 V) = (0 : V ⟶ V) := h.eq_of_src _ _
  have hz (x : V) : x = 0 := congrArg (fun f : V ⟶ V => f.hom x) hh
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

/-- Converting a bounded grading to ranks retains bounded support. -/
theorem fieldFinrank_bounded {V : ℤ → ModuleCat.{u} k}
    (h : BoundedFiniteFieldGrading V) :
    ∃ lo hi : ℤ, ∀ i : ℤ, i < lo ∨ hi < i → Module.finrank k (V i) = 0 := by
  obtain ⟨_, lo, hi, hz⟩ := h
  refine ⟨lo, hi, fun i hi' => ?_⟩
  letI : Subsingleton (V i) := fieldSubsingletonOfIsZero (hz i hi')
  exact Module.finrank_zero_of_subsingleton

/-- A bounded rank function gives a bounded complex with finite-dimensional terms. -/
theorem fieldRankComplex_bounded (r : ℤ → ℕ)
    (h : ∃ lo hi : ℤ, ∀ i : ℤ, i < lo ∨ hi < i → r i = 0) :
    BoundedFiniteFieldGrading (fieldRankComplex k r).X := by
  obtain ⟨lo, hi, hz⟩ := h
  refine ⟨fun i => ?_, lo, hi, fun i hi' => ?_⟩
  · change FiniteDimensional k (Fin (r i) → k)
    infer_instance
  · change IsZero (ModuleCat.of k (Fin (r i) → k))
    rw [hz i hi']
    exact ModuleCat.isZero_of_subsingleton _

/-- Choosing a basis in each degree gives an isomorphism of split complexes. -/
noncomputable def fieldRankComplexIso {V : ℤ → ModuleCat.{u} k}
    (h : ∀ i, FiniteDimensional k (V i)) :
    fieldRankComplex k (fun i => Module.finrank k (V i)) ≅ zeroDifferentialComplex V := by
  refine HomologicalComplex.Hom.isoOfComponents (fun i => ?_) (fun i j _ => ?_)
  · letI : FiniteDimensional k (V i) := h i
    exact (Module.finBasis k (V i)).equivFun.symm.toModuleIso
  · change _ ≫ 0 = 0 ≫ _
    simp

section Derived

variable [HasDerivedCategory.{u} (ModuleCat.{u} k)]

local notation "Q" => DerivedCategory.Q (C := ModuleCat k)
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat k)

/-- Perfect means admitting a bounded finite-dimensional representative; over a field
this is the bounded finite free condition. -/
def FieldPerfect (X : D) : Prop :=
  ∃ K : Ch, BoundedFiniteFieldGrading K.X ∧ Nonempty ((Q).obj K ≅ X)

private noncomputable def presentedFieldCohomologyIso
    {K : Ch} {X : D} (e : (Q).obj K ≅ X) (i : ℤ) :
    K.homology i ≅ (H i).obj X :=
  ((DerivedCategory.homologyFunctorFactors (ModuleCat k) i).app K).symm ≪≫ (H i).mapIso e

/-- Over a field, perfectness is equivalent to bounded finite-dimensional cohomology. -/
theorem fieldPerfect_iff_boundedCohomology (X : D) :
    FieldPerfect X ↔ BoundedFiniteFieldGrading (fun i => (H i).obj X) := by
  constructor
  · rintro ⟨K, hK, ⟨e⟩⟩
    exact (boundedFiniteFieldGrading_congr (presentedFieldCohomologyIso e)).mp
      (boundedFiniteFieldCohomology K hK)
  · intro h
    letI := Localization.essSurj Q (HomologicalComplex.quasiIso (ModuleCat k) (ComplexShape.up ℤ))
    let K := (Q).objPreimage X
    let e := (Q).objObjPreimageIso X
    have hK := (boundedFiniteFieldGrading_congr (presentedFieldCohomologyIso e)).mpr h
    exact ⟨zeroDifferentialComplex (fun i => K.homology i), hK,
      ⟨fieldDerivedCohomologyModelIso K ≪≫ e⟩⟩

/-- Perfect objects are precisely those represented by a zero-differential complex of
finite free modules, with ranks zero outside a finite interval. -/
theorem fieldPerfect_iff_rankComplex (X : D) :
    FieldPerfect X ↔ ∃ r : ℤ → ℕ,
      (∃ lo hi : ℤ, ∀ i : ℤ, i < lo ∨ hi < i → r i = 0) ∧
      Nonempty ((Q).obj (fieldRankComplex k r) ≅ X) := by
  constructor
  · rintro ⟨K, hK, ⟨e⟩⟩
    have hH := boundedFiniteFieldCohomology K hK
    exact ⟨fun i => Module.finrank k (K.homology i), fieldFinrank_bounded hH,
      ⟨(Q).mapIso (fieldRankComplexIso hH.1) ≪≫ fieldDerivedCohomologyModelIso K ≪≫ e⟩⟩
  · rintro ⟨r, hr, he⟩
    exact ⟨fieldRankComplex k r, fieldRankComplex_bounded r hr, he⟩

/-- The rank in each coordinate space is recovered by ordinary derived cohomology. -/
theorem fieldRankComplex_cohomology_finrank (r : ℤ → ℕ) (i : ℤ) :
    Module.finrank k ((H i).obj ((Q).obj (fieldRankComplex k r))) = r i := by
  let V : ℤ → ModuleCat.{u} k := fun j => ModuleCat.of k (Fin (r j) → k)
  let e : (H i).obj ((Q).obj (fieldRankComplex k r)) ≅ V i :=
    (DerivedCategory.homologyFunctorFactors (ModuleCat k) i).app (fieldRankComplex k r) ≪≫
      zeroDifferentialHomologyIso V i
  exact e.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun k)

/-- The degreewise ranks are complete and unique invariants of these split models. -/
theorem fieldRankComplex_iso_iff {r s : ℤ → ℕ} :
    Nonempty ((Q).obj (fieldRankComplex k r) ≅ (Q).obj (fieldRankComplex k s)) ↔ r = s := by
  constructor
  · rintro ⟨e⟩
    funext i
    have h := ((H i).mapIso e).toLinearEquiv.finrank_eq
    rw [fieldRankComplex_cohomology_finrank, fieldRankComplex_cohomology_finrank] at h
    exact h
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- Finite-dimensionality in each degree alone does not imply perfectness:
the ranks must also be bounded in support. -/
theorem fieldRankComplex_perfect_iff (r : ℤ → ℕ) :
    FieldPerfect ((Q).obj (fieldRankComplex k r)) ↔
      ∃ lo hi : ℤ, ∀ i : ℤ, i < lo ∨ hi < i → r i = 0 := by
  rw [fieldPerfect_iff_rankComplex]
  constructor
  · rintro ⟨s, hs, e⟩
    obtain rfl := fieldRankComplex_iso_iff.mp e
    exact hs
  · intro h
    exact ⟨r, h, ⟨Iso.refl _⟩⟩

end Derived

end GLCFoundations
