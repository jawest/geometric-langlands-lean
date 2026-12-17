import GLCSeqClip
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Coherent
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly SimplicialCategory CoherentNerve.Corner
open Ordinal (interval adjacent_index)
variable {k : Type u} [Field k] (D : naturals ⟶ ambient k) {a b : ℕ}

namespace Example
open Square.Rational (N C side side_faces coefficient coefficient_eq actualPath)
open FiberCone.Cospan (line z)
open CochainComplex

/-- The first two arrows are zero on the rational line and the
inclusion into its zero-map cone. The first triangle has coefficient 1. -/
def diagram : naturals ⟶ ambient ℚ := repeatLast (side 1)
def flat : naturals ⟶ ambient ℚ :=
  repeatLast (CoherentNerve.triangle z (mappingCone.inr z))

theorem agreement (e : naturals _⦋1⦌) : diagram.app _ e = flat.app _ e := by
  apply same_edges
  intro i
  have h := CoherentNerve.triangle_faces z (mappingCone.inr z)
  rw [show z ≫ mappingCone.inr z = 0 from zero_comp] at h
  fin_cases i
  · exact (side_faces 1).2.1.trans h.2.1.symm
  · exact (side_faces 1).2.2.trans h.2.2.symm
  exact (side_faces 1).1.trans h.1.symm

theorem spine_agreement : inclusion ≫ diagram = inclusion ≫ flat :=
  spine_ext (fun j => agreement (inclusion.app _ (generator j)))

theorem moving : ¬ ∃ a, trianglePath (C := Ch ℚ) (side 1) = (sHom _ _).σ 0 a := by
  rintro ⟨a,e⟩
  change actualPath 1 = ((mappingModule ℚ line C).σ 0).hom a at e
  have b := coefficient_eq 1
  unfold coefficient at b
  dsimp only at b
  rw [e,simplexRead_degenerate] at b
  simp at b

theorem no_strict (u : ComposableArrows (Ch ℚ) 2) : side 1 ≠ strict u := by
  intro e
  apply moving
  rw [e]
  let g := u.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide))
  exact ⟨homEquiv' _ _ g,(ConeRotation.constant_degen g).symm⟩

theorem changes_track : diagram ≠ flat := by
  intro h
  have e := congrArg (fun v : naturals ⟶ ambient ℚ => v.app _ firstThree) h
  change (repeatLast (side 1)).app _ firstThree =
    (repeatLast (CoherentNerve.triangle z (mappingCone.inr z))).app _ firstThree at e
  rw [first_value,first_value] at e
  exact no_strict (ComposableArrows.mk₂ z (mappingCone.inr z)) e

theorem not_extended {F : ℕ → Ch ℚ} (f : ∀ j, F j ⟶ F (j+1)) : diagram ≠ extended f := by
  intro h
  apply no_strict (firstThree.{1}.down ⋙ Functor.ofSequence f)
  exact (first_value (side 1)).symm.trans (congrArg (fun v : naturals ⟶ ambient ℚ =>
    v.app _ firstThree) h)

/-- The actual mixed tetrahedron extends the moving input triangle. -/
def tetra : (ambient ℚ) _⦋3⦌ := Coherent.tetra diagram firstThree

theorem tetra_front : (ambient ℚ).δ 3 tetra = side 1 :=
  (tetra_input diagram firstThree).trans (first_value _)

theorem tetra_sides :
    (ambient ℚ).δ 0 tetra = triangleAt (stepMap diagram) 1 ∧
    (ambient ℚ).δ 1 tetra = cell diagram (show 0 ≤ 2 by decide) ∧
    (ambient ℚ).δ 2 tetra = triangleAt (stepMap diagram) 0 := by
  have face (j : Fin 3) {a b : ℕ} (h : a ≤ b) (e : naturals.δ j firstThree.{1} = interval h) :
      (ambient ℚ).δ j.castSucc tetra = cell diagram h :=
    (tetra_face diagram firstThree j).trans (congrArg ((chosen diagram).cells.app _) e)
  refine ⟨(face 0 (Nat.le_add_right 1 1) ?_).trans (adjacent diagram 1),
    face 1 (show 0 ≤ 2 by decide) ?_,
    (face 2 (Nat.le_add_right 0 1) ?_).trans (adjacent diagram 0)⟩
  all_goals
    apply ULift.ext
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact Subsingleton.elim _ _

theorem regression :
    IsColimitVertex diagram (chosen diagram) ∧
    (forget diagram).app _ (chosen diagram) = cocone (stepMap diagram) ∧
    (ambient ℚ).δ 3 tetra = side 1 ∧ coefficient 1 = 1 ∧
    inclusion ≫ diagram = inclusion ≫ extended (stepMap diagram) ∧
    diagram ≠ extended (stepMap diagram) ∧
    (∀ e : naturals _⦋1⦌, diagram.app _ e = flat.app _ e) ∧ diagram ≠ flat :=
  ⟨universal diagram,chosen_restrict diagram,tetra_front,coefficient_eq 1,same_spine diagram,
    not_extended _,agreement,changes_track⟩
end Example

end GLCFoundations.FieldStages.Weights.Telescope.Coherent
