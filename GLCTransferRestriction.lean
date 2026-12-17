import GLCTransferHead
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

variable {h : p ≫ p = p} {x : ConeData (diagram p h) 0}

theorem preserves (hx : IsColimitVertex (diagram p h) x) :
    IsColimitVertex (extended (repeatMap p)) ((res p h).app (op ⦋0⦌) x) := by
  refine universal_of_model zeroIndex (Ordinal.universal _) (signed_model p h) ?_
  rw [res_leg,← extra_edge p h]
  exact full_model hx

theorem full_exists (D : shape.{u+1} ⟶ ambient k) : Assembly.HasColimit D :=
  Assembly.Union.Tower.small_colimit D size

/-- Restriction detects and preserves colimit cocones for this strict
diagram. Both sides quantify over the full right mapping spaces. -/
theorem transfer (z : ConeData (diagram p h) 0) :
    IsColimitVertex (diagram p h) z ↔
      IsColimitVertex (extended (repeatMap p)) ((res p h).app (op ⦋0⦌) z) := by
  refine ⟨preserves,fun hz => ?_⟩
  obtain ⟨q,hq⟩ := full_exists (diagram p h)
  obtain ⟨a,i,j⟩ := Square.initial_edge hq z
  let R := res p h
  let E := under (extended (repeatMap p))
  have l : E.δ 1 (R.app _ a) = R.app _ q :=
    (FunctorToTypes.naturality _ _ R (SimplexCategory.δ (1 : Fin 2)).op a).symm.trans
      (congrArg (R.app _) i)
  have r : E.δ 0 (R.app _ a) = R.app _ z :=
    (FunctorToTypes.naturality _ _ R (SimplexCategory.δ (0 : Fin 2)).op a).symm.trans
      (congrArg (R.app _) j)
  exact (criterion hq i j).mpr ((criterion (preserves hq) l r).mp hz)

/-- No reference to the chosen strict-composite equality in the statement. -/
theorem along_iff (z : ConeData (diagram p h) 0) :
    IsColimitVertex (diagram p h) z ↔
      IsColimitVertex (along ≫ diagram p h)
        ((Cocones.restrict along (d := diagram p h) rfl).app (op ⦋0⦌) z) := by
  have e (D : naturals ⟶ ambient k) (q : along ≫ diagram p h = D) :
      IsColimitVertex (along ≫ diagram p h)
        ((Cocones.restrict along (d := diagram p h) rfl).app (op ⦋0⦌) z) ↔
      IsColimitVertex D ((Cocones.restrict along q).app (op ⦋0⦌) z) := by
    subst D; rfl
  exact (transfer z).trans (e _ (restrict_eq p h)).symm

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
