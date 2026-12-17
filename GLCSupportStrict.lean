import GLCSupportExtension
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

open MonoidalCategory
open scoped Spaces
variable {P Y : SSet.{u}}

/-- A strict family on the stages extends to the entire mapping space
relative to any prescribed parameter subcomplex. The equations use the
same maps as the edges of imageCone. -/
theorem strict_extension (a : Good A) [SSet.KanComplex Y] (Q : P.Subcomplex)
    (f : ∀ s, atStage F A s ⊗ P ⟶ Y)
    (h : ∀ {s t} (i : s ≤ t), up F A i ▷ P ≫ f t = f s)
    (g : (functor A).obj (∐ F) ⊗ (Q : SSet) ⟶ Y)
    (w : ∀ s, put F A s ▷ (Q : SSet) ≫ g = atStage F A s ◁ Q.ι ≫ f s) :
    ∃ d : (functor A).obj (∐ F) ⊗ P ⟶ Y,
      (∀ s, put F A s ▷ P ≫ d = f s) ∧ (functor A).obj (∐ F) ◁ Q.ι ≫ d = g := by
  obtain ⟨r,e,_⟩ := compatible_family F A f h
  have v : Q.ι ≫ MonoidalClosed.curry r =
      MonoidalClosed.curry g ≫ Spaces.restrict (comparison F A) Y := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left,MonoidalClosed.uncurry_curry,Spaces.restrict,
      MonoidalClosed.uncurry_pre_app,MonoidalClosed.uncurry_curry]
    apply param_ext (smallColimit F A)
    intro s
    change enter F A s ▷ _ ≫ _ = enter F A s ▷ _ ≫ _
    rw [← assoc (enter F A s ▷ _) (comparison F A ▷ _),
      ← MonoidalCategory.comp_whiskerRight,enter_comp,w,← e s]
    rfl
  obtain ⟨d,l,m⟩ := extension F a Q _ _ v
  have u := congrArg MonoidalClosed.uncurry l
  rw [Spaces.restrict,MonoidalClosed.uncurry_pre_app,MonoidalClosed.uncurry_curry] at u
  refine ⟨MonoidalClosed.uncurry d,fun s => ?_,?_⟩
  · rw [← enter_comp,MonoidalCategory.comp_whiskerRight,assoc,u,e]
  rw [← MonoidalClosed.uncurry_natural_left,m,MonoidalClosed.uncurry_curry]

end GLCFoundations.FieldStages.Weights.FiniteSupport
