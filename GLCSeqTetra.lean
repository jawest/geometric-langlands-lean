import GLCSeqChoices
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Coherent
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly SimplicialCategory CoherentNerve.Corner
open Ordinal (interval adjacent_index)
variable {k : Type u} [Field k] (D : naturals ⟶ ambient k) {a b : ℕ}

/-- The tetrahedron over a composable pair of index arrows. -/
def tetra (z : naturals _⦋2⦌) : (ambient k) _⦋3⦌ :=
  (chosen D).cells.app _ z

theorem front_three : SimplexCategory.δ (3 : Fin 4) = front 2 0 := by
  ext i : 3
  fin_cases i <;> rfl

theorem tetra_input (z : naturals _⦋2⦌) :
    (ambient k).δ 3 (tetra D z) = D.app _ z := by
  change (ambient k).map (SimplexCategory.δ (3 : Fin 4)).op _ = _
  rw [front_three]
  exact congrFun (NatTrans.congr_app (chosen D).base _) z

theorem tetra_face (z : naturals _⦋2⦌) (j : Fin 3) :
    (ambient k).δ j.castSucc (tetra D z) = (chosen D).cells.app _ (naturals.δ j z) := by
  have h : SimplexCategory.δ j.castSucc = both (SimplexCategory.δ j) (𝟙 ⦋0⦌) := by
    ext i : 3
    fin_cases j <;> fin_cases i <;> rfl
  change (ambient k).map (SimplexCategory.δ j.castSucc).op _ = _
  rw [h]
  exact (congrFun ((chosen D).cells.naturality (SimplexCategory.δ j).op) z).symm

theorem side_index (z : naturals.{u} _⦋2⦌) (j : Fin 3) :
    ∃ (a b : ℕ) (h : a ≤ b), naturals.δ j z = interval h := by
  let r := (naturals.δ j z).down
  refine ⟨r.left,r.right,leOfHom r.hom,ULift.ext _ _ ?_⟩
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact Subsingleton.elim _ _

/-- All four faces, even for a nonconstant track in the diagram. -/
theorem tetra_faces (z : naturals _⦋2⦌) :
    (ambient k).δ 3 (tetra D z) = D.app _ z ∧
    ∀ j : Fin 3, ∃ (a b : ℕ) (h : a ≤ b),
      naturals.δ j z = interval h ∧ (ambient k).δ j.castSucc (tetra D z) = cell D h := by
  refine ⟨tetra_input D z,fun j => ?_⟩
  obtain ⟨i,l,h,e⟩ := side_index z j
  exact ⟨i,l,h,e,(tetra_face D z j).trans (congrArg ((chosen D).cells.app _) e)⟩

end GLCFoundations.FieldStages.Weights.Telescope.Coherent
