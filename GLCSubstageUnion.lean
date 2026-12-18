import GLCSubstageExhaust
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex
open scoped Classical
open FieldStages.Weights (Ch)
variable {k : Type u} [Field k] {X Y A : Ch k}
open Simplicial Opposite
variable (X)

abbrev left (S T : Stage X) := homOfLE (show S ≤ S ⊔ T from le_sup_left)
abbrev right (S T : Stage X) := homOfLE (show T ≤ S ⊔ T from le_sup_right)

variable (G : Ch k ⥤ Type u)

theorem eventual_element (h : ∀ S : Stage X, Function.Injective (G.map (inc S)))
    {S T : Stage X} (x : G.obj (obj S)) (y : G.obj (obj T)) :
    G.map (inc S) x = G.map (inc T) y ↔
    G.map ((diagram X).map (left X S T)) x = G.map ((diagram X).map (right X S T)) y := by
  rw [← (h (S ⊔ T)).eq_iff,← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply]
  change _ ↔ G.map (incl le_sup_left ≫ inc (S ⊔ T)) x = G.map (incl le_sup_right ≫ inc (S ⊔ T)) y
  rw [incl_inc,incl_inc]

theorem type_colimit (h : ∀ S : Stage X, Function.Injective (G.map (inc S)))
    (surj : ∀ x : G.obj X, ∃ S : Stage X, ∃ y, G.map (inc S) y = x) :
    Nonempty (IsColimit (G.mapCocone (cocone X))) := by
  let D := diagram X ⋙ G
  apply (Types.isColimit_iff_bijective_desc _).mpr
  constructor
  · intro x y
    obtain ⟨S,f,rfl⟩ := Types.Quot.jointly_surjective x
    obtain ⟨T,g,rfl⟩ := Types.Quot.jointly_surjective y
    intro e
    have r : D.map (left X S T) f = D.map (right X S T) g :=
      (eventual_element X G h (S := S) (T := T) f g).mp e
    exact (Types.Quot.map_ι (F := D) (f := left X S T) f).symm.trans
      ((congrArg (Types.Quot.ι D _) r).trans (Types.Quot.map_ι (F := D) (f := right X S T) g))
  intro x
  obtain ⟨S,y,e⟩ := surj x
  exact ⟨Types.Quot.ι D S y,e⟩

def ordinary : IsColimit (cocone X) := by
  apply HomologicalComplex.isColimitOfEval
  intro i
  letI := Stage.filtered X
  let E := eval (ModuleCat.{u} k) (ComplexShape.up ℤ) i
  letI : ReflectsColimit (diagram X ⋙ E) (forget (ModuleCat.{u} k)) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects (forget (ModuleCat.{u} k))
  refine (type_colimit X (E ⋙ forget (ModuleCat.{u} k)) (fun S => (S.W i).subtype_injective) ?_).some
  intro x
  obtain ⟨S,h⟩ := exhaust (X := X) i x
  exact ⟨S,⟨x,h⟩,rfl⟩

def homColimit (a : BoundedFiniteFieldGrading A.X) :
    IsColimit ((coyoneda.obj (op A)).mapCocone (cocone X)) :=
  (type_colimit X (coyoneda.obj (op A)) (fun S _ _ h => (cancel_mono (inc S)).mp h)
    (factor a)).some

end GLCFoundations.FiniteSubcomplex
