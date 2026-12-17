import GLCOrdSpine
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Ordinal
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly Cocones.Lifting
open SimplicialModule.Boundary
variable {n m l : ℕ} {s t : SimplexCategoryᵒᵖ} {S K E : SSet.{u}}
variable {d : K ⟶ S} {i : Fin (n+3)}
open SimplicialCategory CoherentNerve.Corner
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ j, F j ⟶ F (j+1))
variable {a b : ℕ}

/-- Convert a lifting hypothesis stated with Mathlib horn inclusions
into the face formulation used for adjoining one interval. -/
theorem inner_of_horn {p : E ⟶ K}
    (h : ∀ (n : ℕ) (i : Fin (n+3)), 0 < i → i < Fin.last (n+2) →
      HasLiftingProperty (Λ[n+2,i]).ι p) : Inner p := by
  intro n i hi hl w y e
  let v : Span.Under.Fan E i := {
    face := fun j hj => w.face ⟨j,hj⟩
    overlap := fun a b hab ha hb =>
      w.compat ⟨b.succ,hb⟩ ⟨a.castSucc,ha⟩ _ _ (SimplexCategory.δ_comp_δ hab) }
  have sq : CommSq v.glue (Λ[n+2,i]).ι p (SSet.yonedaEquiv.symm y) := by
    constructor
    apply SSet.horn.hom_ext
    intro j hj
    exact (congrArg (p.app _) (v.glue_face j hj)).trans (e ⟨j,hj⟩).symm
  haveI := h n i hi hl
  obtain ⟨z,hz⟩ := SSet.yonedaEquiv.symm.surjective sq.lift
  refine ⟨z,?_,?_⟩
  · intro j
    have u := v.glue_face j.val j.property
    rw [← sq.fac_left,← hz,NatTrans.comp_app] at u
    exact u
  have r := sq.fac_right
  rw [← hz] at r
  have g := congrArg SSet.yonedaEquiv r
  rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at g
  exact g

/-- Left lifting against every map with all inner horn lifts. -/
theorem inner_anodyne {p : E ⟶ K}
    (h : ∀ (n : ℕ) (i : Fin (n+3)), 0 < i → i < Fin.last (n+2) →
      HasLiftingProperty (Λ[n+2,i]).ι p) : HasLiftingProperty inclusion p :=
  spine_lifting (inner_of_horn h)

end GLCFoundations.FieldStages.Weights.Telescope.Ordinal
