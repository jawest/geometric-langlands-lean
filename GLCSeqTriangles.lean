import GLCSeqLift
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Coherent
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly SimplicialCategory CoherentNerve.Corner
open Ordinal (interval adjacent_index)
variable {k : Type u} [Field k] (D : naturals ⟶ ambient k) {a b : ℕ}

/-- The (0,0) mixed simplices of the extended cocone. -/
abbrev actualLeg (j : ℕ) : (ambient k) _⦋1⦌ := (chosen D).cells.app _ (node j)

abbrev leg (j : ℕ) : obj D j ⟶ apex D := legMap (stepMap D) j

/-- This triangle uses the actual arrow that D assigns to the interval,
which may differ from the iterated composite of the steps. -/
abbrev cell (h : a ≤ b) : (ambient k) _⦋2⦌ :=
  (chosen D).cells.app _ (interval h)

theorem adjacent (j : ℕ) :
    cell D (Nat.le_add_right j 1) = triangleAt (stepMap D) j := by
  rw [cell,adjacent_index,same_triangle]

theorem front_edge (h : a ≤ b) : (ambient k).δ 2 (cell D h) = edge (arrowAt D h) := by
  change (ambient k).map (SimplexCategory.δ (2 : Fin 3)).op _ = _
  rw [← Span.base_zero,← image_eq]
  exact congrFun (NatTrans.congr_app (chosen D).base _) (interval h)

theorem left_face (h : a ≤ b) : (ambient k).δ 1 (cell D h) = actualLeg D a := by
  have e : (ambient k).map (both (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)).op (cell D h) =
      actualLeg D a :=
    (congrFun ((chosen D).cells.naturality (SimplexCategory.δ (1 : Fin 2)).op) (interval h)).symm.trans
      (congrArg ((chosen D).cells.app _) (Ordinal.left_vertex h))
  rw [both_right,Span.seam_zero] at e
  exact e

theorem right_face (h : a ≤ b) : (ambient k).δ 0 (cell D h) = actualLeg D b := by
  have e : (ambient k).map (both (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)).op (cell D h) =
      actualLeg D b :=
    (congrFun ((chosen D).cells.naturality (SimplexCategory.δ (0 : Fin 2)).op) (interval h)).symm.trans
      (congrArg ((chosen D).cells.app _) (Ordinal.right_vertex h))
  rw [both_left] at e
  exact e

theorem leg_eq (j : ℕ) : actualLeg D j = edge (leg D j) := by
  rw [← left_face D (Nat.le_add_right j 1),adjacent]
  exact (Telescope.triangle_faces (stepMap D) j).2.2

theorem faces (h : a ≤ b) :
    (ambient k).δ 2 (cell D h) = edge (arrowAt D h) ∧
    (ambient k).δ 1 (cell D h) = edge (leg D a) ∧
    (ambient k).δ 0 (cell D h) = edge (leg D b) :=
  ⟨front_edge D h,(left_face D h).trans (leg_eq D a),(right_face D h).trans (leg_eq D b)⟩

end GLCFoundations.FieldStages.Weights.Telescope.Coherent
