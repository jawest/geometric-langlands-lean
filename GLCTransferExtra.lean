import GLCTransferAppend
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

abbrev star : shape.{u} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ Shape.star)

def extra (a : shape.{u} _⦋n⦌) : shape.{u} _⦋n+1⦌ := ULift.up (append a.down)

theorem extra_head (a : shape.{u} _⦋n⦌) :
    shape.map (Right.initial n).op (extra a) = a := by
  apply ULift.ext
  exact words fun _ _ l => entry_old a.down l

theorem extra_tip (a : shape.{u} _⦋n⦌) :
    shape.map (Right.tip n).op (extra a) = star :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

theorem extra_pull (f : ⦋m⦌ ⟶ ⦋n⦌) (a : shape.{u} _⦋n⦌) :
    extra (shape.map f.op a) = shape.map (Right.extend f).op (extra a) := by
  apply ULift.ext
  apply words
  intro i j l
  let b := (shape.map f.op a).down
  change entry b l = entry a.down ((val (Right.extend f)).monotone l)
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last =>
      exact ((append b).map_id (Fin.last _)).trans ((append a.down).map_id (val (Right.extend f) (Fin.last _))).symm
    | cast i =>
      rw [entry_cross]
      generalize_proofs
      simp only [val, Right.extend_tip, Right.extend_old]
      exact (entry_cross a.down (val f i)).symm
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact (not_le_of_gt (Fin.castSucc_lt_last j) l).elim
    | cast i =>
      have h := Fin.castSucc_le_castSucc_iff.mp l
      rw [entry_old b h]
      generalize_proofs
      simp only [val, Right.extend_old]
      exact (entry_old a.down ((val f).monotone h)).symm

theorem extra_edge (p : X ⟶ X) (h : p ≫ p = p) :
    (diagram p h).app _ (extra star) = edge p := by
  apply congrArg (@strict _ _ _ 1)
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [eqToHom_refl,Category.id_comp]
  exact (Category.comp_id p).symm

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
