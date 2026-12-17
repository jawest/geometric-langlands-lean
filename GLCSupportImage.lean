import GLCSupportCone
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

variable (A : Ch k)

abbrev imageDiagram : shape J ⟶ Spaces.nerve.{u} := strictDiagram F ≫ Spaces.toSpaces A

/-- Apply the enriched mapping-space functor to all mixed simplices
of the augmented finite-subset diagram. -/
abbrev imageCone : ConeData (imageDiagram F A) 0 :=
  Spaces.applyCone (Spaces.toSpaces A) (cone F)

theorem tip :
    (imageCone F A).tip = Right.point ((Spaces.fromSource A).obj (∐ F)) :=
  simplicialNerveVertices.injective rfl

theorem stage_edge {s t : Finset J} (h : s ≤ t) :
    (imageDiagram F A).app _ (interval h) =
      edge (Spaces.post A ((diagram F).map (homOfLE h))) := by
  have e : (strictDiagram F).app _ (interval h) = edge ((diagram F).map (homOfLE h)) := by
    change strict (ComposableArrows.mk₁ (homOfLE h) ⋙ diagram F) = _
    apply congrArg (@strict (Ch k) _ _ 1)
    refine ComposableArrows.ext₁ rfl rfl ?_
    rw [eqToHom_refl,eqToHom_refl,id_comp,comp_id]
    rfl
  change (Spaces.toSpaces A).app _ ((strictDiagram F).app _ (interval h)) = _
  rw [e,Spaces.edge_post]

theorem image_edge (s : Finset J) :
    (imageCone F A).cells.app _ (vertex s) = edge (Spaces.post A (inc F s)) := by
  change (Spaces.toSpaces A).app _ ((cone F).cells.app _ (vertex s)) = _
  rw [leg_edge]
  exact Spaces.edge_post A _

/-- The comparison with the Kan union commutes strictly with the
actual arrows read off the join, before passing to any quotient. -/
theorem image_leg (s : Finset J) :
    enter F A s ≫ comparison F A =
      (show (functor A).obj ((diagram F).obj s) ⟶ (functor A).obj (∐ F) from
        Spaces.post A (inc F s)) ∧
    (imageCone F A).cells.app _ (vertex s) =
      edge (X := (Spaces.fromSource A).obj ((diagram F).obj s))
        (Y := (Spaces.fromSource A).obj (∐ F))
          (show (functor A).obj ((diagram F).obj s) ⟶ (functor A).obj (∐ F) from
            enter F A s ≫ comparison F A) := by
  have h : enter F A s ≫ comparison F A = Spaces.post A (inc F s) :=
    (enter_comp F A s).trans (post A _)
  refine ⟨h,?_⟩
  rw [image_edge]
  exact congrArg (fun f : (Spaces.fromSource A).obj ((diagram F).obj s) ⟶
    (Spaces.fromSource A).obj (∐ F) => edge f) h.symm

end GLCFoundations.FieldStages.Weights.FiniteSupport
