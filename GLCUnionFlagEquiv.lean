import GLCUnionFlagRelative
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Resolution
variable {J : Type u} {k : Type u} [Field k] (F : J → Ch k) (A : Ch k)
variable {n m p q : ℕ} {t r : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} q}
open FiniteSupport (small put enter takeAt up)

open MonoidalClosed
variable (Y : SSet.{u})
def prism : bar F A ⊗ (maps (bar F A) Y ⊗ I) ⟶ tube F A ⊗ maps (bar F A) Y where
  app _ z := (mark z.1 z.2.2,z.2.1)
  naturality _ _ _ := rfl

/-- Restricting along the resolution is a simplicial homotopy equivalence. -/
theorem equiv [SSet.KanComplex Y] : Straight.EquivMap (index F A Y) := by
  obtain ⟨v,h,l⟩ := extend F A Y
  let g := curry (top F A ▷ _ ≫ v)
  have a : index F A Y ≫ g = 𝟙 _ := by
    apply uncurry_injective
    unfold g
    rw [uncurry_natural_left,uncurry_curry,uncurry_eq]
    ext t ⟨x,y⟩ : 2
    exact l x y
  refine ⟨g,?_,curry (prism F A Y ≫ v),?_,?_⟩
  · rw [a]
    exact ⟨{app := fun _ z => z.1,naturality := fun _ _ _ => rfl},rfl,rfl⟩
  · apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,uncurry_eq]
    ext t ⟨x,y⟩ : 2
    exact h x y
  apply uncurry_injective
  unfold g
  rw [uncurry_natural_left,uncurry_curry,index,Spaces.restrict,uncurry_pre_app,uncurry_curry]
  ext t ⟨x,y⟩ : 2
  exact congrArg (fun z => v.app t (z,y)) (top_project x).symm

end Resolution
end GLCFoundations.Spaces.Subsets
