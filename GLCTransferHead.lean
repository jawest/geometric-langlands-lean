import GLCTransferUniversal
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
variable {k : Type u} [Field k] {X Y : Ch k} {p : X ⟶ X}
variable {n m : ℕ} {S K : SSet.{u}}
open Span.Under hiding under target

abbrev zeroIndex : naturals.{u} _⦋0⦌ :=
  naturals.δ 1 (Ordinal.interval (Nat.le_succ 0))

theorem at_star : along.{u}.app _ zeroIndex = star :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

theorem head_leg (p : X ⟶ X) :
    leg zeroIndex (Ordinal.chosen (repeatMap p)) = edge (headMap p) := by
  let f := repeatMap p
  have e := FunctorToTypes.naturality _ _ (Ordinal.chosen f).cells
    (SimplexCategory.δ (1 : Fin 2)).op (Ordinal.interval (Nat.le_succ 0))
  change leg zeroIndex (Ordinal.chosen f) = (ambient k).map (both (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)).op
    (Ordinal.triangle f (Nat.le_succ 0)) at e
  rw [both_right,Span.seam_zero] at e
  exact e.trans (Ordinal.left_leg f _)

variable (s : Splitting p Y)
include s in
theorem head_split :
    SplitsAt (gen p) (gen (headMap p)) := by
  refine ⟨gen (s.project ≫ s.ι),?_,?_⟩
  · rw [← gen_comp,← assoc,headMap,s.leg_project,s.proj]
  rw [← gen_comp,assoc,← gen_id]
  exact (mappingGen_eq_iff k _ _).mpr ⟨s.homotopy.symm⟩

theorem signed_model (p : X ⟶ X) (h : p ≫ p = p) :
    Model (edge p) (leg zeroIndex (Ordinal.chosen (repeatMap p))) := by
  rw [head_leg]
  exact ⟨_,_,qedge p,qedge (headMap p),rfl,rfl,head_split (canonical p h)⟩

abbrev res (p : X ⟶ X) (h : p ≫ p = p) :=
  Cocones.restrict along (restrict_eq p h)

theorem res_leg {h : p ≫ p = p} (z : ConeData (diagram p h) 0) :
    leg zeroIndex ((res p h).app (op ⦋0⦌) z) = leg star z :=
  congrArg (z.cells.app _) at_star

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
