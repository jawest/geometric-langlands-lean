import GLCSupportTerms
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open SimplicialCategory HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.FiniteSupport
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open PerfectNerve (Good)
variable {k : Type u} [Field k] {X Y A B : Ch k} {J : Type u}
open CochainComplex.HomComplex TruncatedHom ConnectiveFiber SimplicialModule
variable (F : J → Ch k)

open Mapping (chains maps)
/-- Project by a chain map. Injectivity of the readout includes the
cycle submodule in degree zero, so the lift preserves its equation. -/
theorem chain_factor (a : BoundedFiniteFieldGrading A.X) (n : ℕ)
    (x : ((chains A).obj (∐ F)).X n) :
    ∃ s, ∃ y : ((chains A).obj ((diagram F).obj s)).X n,
      (((chains A).map (inc F s)).f n).hom y = x := by
  let K := linearHomComplex k A (∐ F)
  obtain ⟨s,h⟩ := cochain F a ((read K n).hom x)
  refine ⟨s,(((chains A).map (cut F s)).f n).hom x,?_⟩
  have e := congrArg (fun f => ModuleCat.Hom.hom (HomologicalComplex.Hom.f f n) x)
    ((chains A).map_comp (cut F s) (inc F s)).symm
  refine e.trans ?_
  apply (ModuleCat.mono_iff_injective (read K n)).mp inferInstance
  have t := read_map (postcompose (R := k) (F := A) (cut F s ≫ inc F s)) n
  exact (congrArg (fun f => ModuleCat.Hom.hom f x) t).trans h

theorem eventual_element (G : Ch k ⥤ Type u) {s t : Finset J}
    (f : G.obj ((diagram F).obj s)) (g : G.obj ((diagram F).obj t)) :
    G.map (inc F s) f = G.map (inc F t) g ↔
      G.map ((diagram F).map (FieldStages.left s t)) f = G.map ((diagram F).map (FieldStages.right s t)) g := by
  have e := eventual G (coproductIsCoproduct F) (s := s) (t := t)
    (fun _ : PUnit.{u+1} => f) (fun _ : PUnit.{u+1} => g)
  exact ⟨fun h => congrFun (e.mp (funext fun _ => h)) PUnit.unit,
    fun h => congrFun (e.mpr (funext fun _ => h)) PUnit.unit⟩

theorem type_colimit (G : Ch k ⥤ Type u)
    (surj : ∀ x : G.obj (∐ F), ∃ s, ∃ y, G.map (inc F s) y = x) :
    Nonempty (IsColimit (G.mapCocone (coc F))) := by
  let D := diagram F ⋙ G
  apply (Types.isColimit_iff_bijective_desc _).mpr
  constructor
  · intro x y
    obtain ⟨s,f,rfl⟩ := Types.Quot.jointly_surjective x
    obtain ⟨t,g,rfl⟩ := Types.Quot.jointly_surjective y
    intro e
    have r : D.map (FieldStages.left s t) f = D.map (FieldStages.right s t) g :=
      (eventual_element F G (s := s) (t := t) f g).mp e
    exact (Types.Quot.map_ι (F := D) (f := FieldStages.left s t) f).symm.trans
      ((congrArg (Types.Quot.ι D _) r).trans (Types.Quot.map_ι (F := D) (f := FieldStages.right s t) g))
  intro f
  obtain ⟨s,g,r⟩ := surj f
  exact ⟨Types.Quot.ι D s g,r⟩

def chainsColimit (a : BoundedFiniteFieldGrading A.X) :
    IsColimit ((chains A).mapCocone (coc F)) := by
  apply HomologicalComplex.isColimitOfEval
  intro n
  letI := filtered J
  let E := eval (Mod k) (ComplexShape.down ℕ) n
  letI : ReflectsColimit ((diagram F ⋙ chains A) ⋙ E) (forget (Mod k)) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects (forget (Mod k))
  exact (type_colimit F (chains A ⋙ E ⋙ forget (Mod k)) (chain_factor F a n)).some

/-- Inverse Dold–Kan preserves this colimit. -/
def moduleColimit (a : BoundedFiniteFieldGrading A.X) :
    IsColimit ((maps A).mapCocone (coc F)) := by
  letI : (Abelian.DoldKan.Γ (A := Mod k)).IsEquivalence :=
    inferInstanceAs (Abelian.DoldKan.equivalence (A := Mod k)).inverse.IsEquivalence
  exact isColimitOfPreserves Abelian.DoldKan.Γ (chainsColimit F a)


abbrev functor (A : Ch k) : Ch k ⥤ SSet.{u} := maps A ⋙ forgetToSSet k

theorem post (A : Ch k) (f : X ⟶ Y) : (functor A).map f = Spaces.post A f := by
  change underlyingMap ((maps A).map f) = _
  rw [Mapping.maps_push]
  rfl

def spaceColimit (a : BoundedFiniteFieldGrading A.X) :
    IsColimit ((functor A).mapCocone (coc F)) := by
  letI := filtered J
  letI : PreservesColimitsOfShape (Finset J) (forgetToSSet k) := by
    apply preservesColimitsOfShape_of_evaluation
    intro j
    exact inferInstanceAs (PreservesColimitsOfShape (Finset J)
      ((evaluation SimplexCategoryᵒᵖ (Mod k)).obj j ⋙ forget (Mod k)))
  exact isColimitOfPreserves (forgetToSSet k) (moduleColimit F a)

end GLCFoundations.FieldStages.Weights.FiniteSupport
