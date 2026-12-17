import GLCSimplexStageSupport

/-! # The ordinary filtered colimit in simplicial modules -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FieldStages
open scoped Classical
open HomologicalComplex
variable {k : Type u} [Field k]
local notation "Ch" => SquareTotal.Ch k
local notation "M" => Mod k
variable (X : CochainComplex (ModuleCat.{u} k) ℤ)
open Simplicial Opposite CochainComplex.HomComplex TruncatedHom ConnectiveFiber
namespace Mapping
variable {A B : CochainComplex (ModuleCat.{u} k) ℤ}

theorem eventual_element (G : Ch ⥤ Type u) {s t : Finset (vectors X)}
    (f : G.obj ((stages X).obj s)) (g : G.obj ((stages X).obj t)) :
    G.map (inc X s) f = G.map (inc X t) g ↔
      G.map ((stages X).map (left s t)) f = G.map ((stages X).map (right s t)) g := by
  have e := eventual G (fieldBasisCofanIsColimit (basis X)) (s := s) (t := t)
    (fun _ : PUnit.{u+1} => f) (fun _ : PUnit.{u+1} => g)
  exact ⟨fun h => congrFun (e.mp (funext fun _ => h)) PUnit.unit,
    fun h => congrFun (e.mpr (funext fun _ => h)) PUnit.unit⟩

theorem type_colimit (G : Ch ⥤ Type u)
    (surj : ∀ x : G.obj (model X), ∃ s, ∃ y, G.map (inc X s) y = x) :
    Nonempty (IsColimit (G.mapCocone (splitCocone X))) := by
  let D := stages X ⋙ G
  apply (Types.isColimit_iff_bijective_desc _).mpr
  constructor
  · intro x y
    obtain ⟨s,f,rfl⟩ := Types.Quot.jointly_surjective x
    obtain ⟨t,g,rfl⟩ := Types.Quot.jointly_surjective y
    intro e
    have r : D.map (left s t) f = D.map (right s t) g :=
      (eventual_element X G (s := s) (t := t) f g).mp e
    exact (Types.Quot.map_ι (F := D) (f := left s t) f).symm.trans
      ((congrArg (Types.Quot.ι D _) r).trans (Types.Quot.map_ι (F := D) (f := right s t) g))
  intro f
  obtain ⟨s,g,r⟩ := surj f
  exact ⟨Types.Quot.ι D s g,r⟩

def chainsColimit (a : BoundedFiniteFieldGrading A.X) :
    IsColimit ((chains A).mapCocone (splitCocone X)) := by
  apply HomologicalComplex.isColimitOfEval
  intro n
  letI := filtered (vectors X)
  let E := eval M (ComplexShape.down ℕ) n
  letI : ReflectsColimit ((stages X ⋙ chains A) ⋙ E) (forget M) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects (forget M)
  exact (type_colimit X (chains A ⋙ E ⋙ forget M) (chain_factor X a n)).some

/-- Inverse Dold–Kan preserves this colimit. -/
def moduleColimit (a : BoundedFiniteFieldGrading A.X) :
    IsColimit ((maps A).mapCocone (splitCocone X)) := by
  letI : (Abelian.DoldKan.Γ (A := M)).IsEquivalence :=
    inferInstanceAs (Abelian.DoldKan.equivalence (A := M)).inverse.IsEquivalence
  exact isColimitOfPreserves Abelian.DoldKan.Γ (chainsColimit X a)

abbrev level (A : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℕ) : Ch ⥤ Type u :=
  maps A ⋙ (evaluation SimplexCategoryᵒᵖ M).obj (op ⦋n⦌) ⋙ forget M

theorem simplex_factor (a : BoundedFiniteFieldGrading A.X) (n : ℕ)
    (x : (mappingModule k A (model X)).obj (op ⦋n⦌)) :
    ∃ s, ∃ y : (mappingModule k A ((stages X).obj s)).obj (op ⦋n⦌),
      ((FiberCone.push k A (inc X s)).app (op ⦋n⦌)).hom y = x := by
  letI := filtered (vectors X)
  let e := isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ M).obj (op ⦋n⦌))
    (moduleColimit X a)
  simp only [← maps_push]
  exact Types.jointly_surjective_of_isColimit (isColimitOfPreserves (forget M) e) x

/-- No finiteness assumption on the source is needed for detection. -/
theorem simplex_eventual (n : ℕ) {s t : Finset (vectors X)}
    (f : (mappingModule k A ((stages X).obj s)).obj (op ⦋n⦌))
    (g : (mappingModule k A ((stages X).obj t)).obj (op ⦋n⦌)) :
    ((FiberCone.push k A (inc X s)).app (op ⦋n⦌)).hom f =
      ((FiberCone.push k A (inc X t)).app (op ⦋n⦌)).hom g ↔
    ((FiberCone.push k A ((stages X).map (left s t))).app (op ⦋n⦌)).hom f =
      ((FiberCone.push k A ((stages X).map (right s t))).app (op ⦋n⦌)).hom g := by
  simp only [← maps_push]
  exact eventual_element X (level A n) (s := s) (t := t) f g

end Mapping
end GLCFoundations.FieldStages
