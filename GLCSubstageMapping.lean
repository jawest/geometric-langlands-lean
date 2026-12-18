import GLCSubstageChains
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex
open scoped Classical
open FieldStages.Weights (Ch)
variable {k : Type u} [Field k] {X Y A : Ch k}
open FieldStages.Mapping (chains maps maps_push level)
open CochainComplex.HomComplex TruncatedHom ConnectiveFiber ComplexShape
open Simplicial Opposite

variable (X)
/-- Inverse Dold–Kan preserves this colimit. -/
def moduleColimit (a : BoundedFiniteFieldGrading A.X) :
    IsColimit ((maps A).mapCocone (cocone X)) := by
  letI : (Abelian.DoldKan.Γ (A := ModuleCat.{u} k)).IsEquivalence :=
    inferInstanceAs (Abelian.DoldKan.equivalence (A := ModuleCat.{u} k)).inverse.IsEquivalence
  exact isColimitOfPreserves Abelian.DoldKan.Γ (chainsColimit X a)

def normalizedColimit (a : BoundedFiniteFieldGrading A.X) :
    IsColimit (((maps A) ⋙ Abelian.DoldKan.N).mapCocone (cocone X)) := by
  letI : (Abelian.DoldKan.N (A := ModuleCat.{u} k)).IsEquivalence :=
    inferInstanceAs (Abelian.DoldKan.equivalence (A := ModuleCat.{u} k)).functor.IsEquivalence
  exact isColimitOfPreserves Abelian.DoldKan.N (moduleColimit X a)

def spaceColimit (a : BoundedFiniteFieldGrading A.X) :
    IsColimit ((FieldStages.Weights.FiniteSupport.functor A).mapCocone (cocone X)) := by
  letI := Stage.filtered X
  letI : PreservesColimitsOfShape (Stage X) (SimplicialModule.forgetToSSet k) := by
    apply preservesColimitsOfShape_of_evaluation
    intro j
    exact inferInstanceAs (PreservesColimitsOfShape (Stage X)
      ((evaluation SimplexCategoryᵒᵖ (ModuleCat.{u} k)).obj j ⋙ forget (ModuleCat.{u} k)))
  exact isColimitOfPreserves (SimplicialModule.forgetToSSet k) (moduleColimit X a)

theorem simplex_inj (A : Ch k) (n : ℕ) (S : Stage X) :
    Function.Injective ((level A n).map (inc S)) := by
  letI : (Abelian.DoldKan.Γ (A := ModuleCat.{u} k)).IsEquivalence :=
    inferInstanceAs (Abelian.DoldKan.equivalence (A := ModuleCat.{u} k)).inverse.IsEquivalence
  letI : Mono ((chains A).map (inc S)) := mono_of_mono_f _
    (fun i => (ModuleCat.mono_iff_injective _).mpr (chain_inj X A i S))
  have h : Mono ((maps A).map (inc S)) :=
    inferInstanceAs (Mono (Abelian.DoldKan.Γ.map ((chains A).map (inc S))))
  exact (ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp h (op ⦋n⦌))

theorem simplex_factor (a : BoundedFiniteFieldGrading A.X) (n : ℕ)
    (x : (mappingModule k A X).obj (op ⦋n⦌)) :
    ∃ s, ∃ y : (mappingModule k A (obj s)).obj (op ⦋n⦌),
      ((FiberCone.push k A (inc s)).app (op ⦋n⦌)).hom y = x := by
  letI := Stage.filtered X
  let e := isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (ModuleCat.{u} k)).obj (op ⦋n⦌))
    (moduleColimit X a)
  simp only [← maps_push]
  exact Types.jointly_surjective_of_isColimit (isColimitOfPreserves (forget (ModuleCat.{u} k)) e) x

/-- No finiteness assumption on the source is needed for detection. -/
theorem simplex_eventual (n : ℕ) {s t : Stage X}
    (f : (mappingModule k A (obj s)).obj (op ⦋n⦌))
    (g : (mappingModule k A (obj t)).obj (op ⦋n⦌)) :
    ((FiberCone.push k A (inc s)).app (op ⦋n⦌)).hom f =
      ((FiberCone.push k A (inc t)).app (op ⦋n⦌)).hom g ↔
    ((FiberCone.push k A ((diagram X).map (left X s t))).app (op ⦋n⦌)).hom f =
      ((FiberCone.push k A ((diagram X).map (right X s t))).app (op ⦋n⦌)).hom g := by
  simp only [← maps_push]
  exact eventual_element X (level A n) (simplex_inj X A n) (S := s) (T := t) f g

end GLCFoundations.FiniteSubcomplex
