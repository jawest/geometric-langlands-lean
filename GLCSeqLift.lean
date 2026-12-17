import GLCSeqEdges
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Coherent
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly SimplicialCategory CoherentNerve.Corner
open Ordinal (interval adjacent_index)
variable {k : Type u} [Field k] (D : naturals ⟶ ambient k) {a b : ℕ}

/-- Restriction remembers the actual consecutive arrows of D. -/
abbrev forget := Cocones.restrict inclusion (spine_eq D)

theorem covers : Covers (forget D) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  exact Ordinal.covers (spine_eq D)

theorem colimit_iff (x : (under D) _⦋0⦌) :
    IsColimitVertex D x ↔ IsColimitVertex (sequence (stepMap D)) ((forget D).app _ x) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  exact Ordinal.initial_iff (spine_eq D) x

/-- Choose a section simultaneously on every simplex of the spine
cocone space, keeping the tip and the given tracks fixed. -/
def lift : CoconeSpace (stepMap D) ⟶ under D := (covers D).section_exists.choose

theorem lift_forget : lift D ≫ forget D = 𝟙 _ := (covers D).section_exists.choose_spec

theorem lift_tip : lift D ≫ target D = target (sequence (stepMap D)) := by
  rw [← restrict_target inclusion (spine_eq D),← Category.assoc]
  exact (congrArg (fun u => u ≫ target _) (lift_forget D)).trans (Category.id_comp _)

theorem lift_colimit (y : (CoconeSpace (stepMap D)) _⦋0⦌) :
    IsColimitVertex D ((lift D).app _ y) ↔ IsColimitVertex (sequence (stepMap D)) y := by
  rw [colimit_iff,show (forget D).app _ ((lift D).app _ y) = y from
    congrFun (NatTrans.congr_app (lift_forget D) _) y]

abbrev apex := telescope (stepMap D)

def chosen : (under D) _⦋0⦌ := (lift D).app _ (cocone (stepMap D))

theorem chosen_restrict : (forget D).app _ (chosen D) = cocone (stepMap D) :=
  congrFun (NatTrans.congr_app (lift_forget D) _) _

theorem universal : IsColimitVertex D (chosen D) :=
  (lift_colimit D _).mpr (Telescope.colimit (stepMap D))

theorem tip_eq : (chosen D).tip = Right.point (apex D) :=
  congrFun (NatTrans.congr_app (lift_tip D) _) (cocone (stepMap D))

theorem all_lifts (x : (under D) _⦋0⦌) (h : (forget D).app _ x = cocone (stepMap D)) :
    IsColimitVertex D x := by
  rw [colimit_iff,h]
  exact Telescope.colimit (stepMap D)

theorem contractible (y : (under D) _⦋0⦌) :
    Reflection.contracts (Right.space (chosen D) y) := (universal D).2 y

theorem same_triangle (j : ℕ) :
    (chosen D).cells.app _ (inclusion.app _ (generator j)) = triangleAt (stepMap D) j :=
  congrFun (NatTrans.congr_app (congrArg ConeData.cells (chosen_restrict D)) _) (generator j)

end GLCFoundations.FieldStages.Weights.Telescope.Coherent
