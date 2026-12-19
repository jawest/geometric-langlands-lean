import GLCCappedAbsolute
import GLCUnionApex

/-! Postcompose comparison tiles, including arbitrary parameter simplices.
Both projections are computed on the original mixed simplices. -/

open CategoryTheory Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Capped
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open Span.Under (D drop seam_app tail_app)
open Spaces (push applyCone)
open FieldStages.Weights.Telescope (spine_ext assemble_gen generator inclusion naturals)
variable {K S T : SSet.{u+1}} {d : K ⟶ S} {R : Tower K}
  (F : Steps R d) (p : S ⟶ T)
  (h : ∀ i, IsColimitVertex (R.part (d ≫ p) i) (applyCone p (F.x i)))
  {n : ℕ}

def image : Steps R (d ≫ p) where
  x i := applyCone p (F.x i)
  initial := h
  a i := applyCone p (F.a i)
  start i := (congrFun ((push p (R.part d i)).naturality (SimplexCategory.δ 1).op)
    (F.a i)).symm.trans (congrArg ((push p (R.part d i)).app _) (F.start i))
  finish i := (congrFun ((push p (R.part d i)).naturality (SimplexCategory.δ 0).op)
    (F.a i)).symm.trans (congrArg ((push p (R.part d i)).app _) (F.finish i))

theorem seq_image : F.seq ≫ p = (image F p h).seq := by
  apply spine_ext
  intro i
  rw [Steps.seq,Steps.seq,NatTrans.comp_app,types_comp_apply,assemble_gen,assemble_gen]
  rfl

def tiles (z : Steps.Witness F n) : Steps.Witness (image F p h) n where
  tile i := applyCone p (z.tile i)
  front i := by
    have e := z.front i
    rw [first_edge] at e ⊢
    exact (congrFun ((push p (R.part d i)).naturality (Span.base n).op) (z.tile i)).symm.trans
      (congrArg ((push p (R.part d i)).app _) e)
  seam i := by
    have e := z.seam i
    rw [seam_app] at e ⊢
    refine (congrFun ((push p (R.part d i)).naturality (SimplexCategory.δ 0).op)
      (z.tile i)).symm.trans ((congrArg ((push p (R.part d i)).app _) e).trans ?_)
    exact congrArg ((R.step (d ≫ p) i).app _)
      (congrFun ((push p (R.part d (i+1))).naturality (Span.seam n).op) (z.tile (i+1)))

theorem union_image (z : Steps.Witness F n) :
    (image F p h).toUnion.app (op ⦋n⦌) (tiles F p h z) =
      applyCone p (F.toUnion.app (op ⦋n⦌) z) := by
  apply R.detection
  intro i
  refine ((image F p h).tail_eq _ i).trans ?_
  have e := F.tail_eq z i
  change _ = (R.U d i).δ 0 ((drop (D (R.U d i))).app (op ⦋n⦌) (z.tile i)) at e
  rw [tail_app] at e
  change (R.U (d ≫ p) i).δ 0 ((drop (D (R.U (d ≫ p) i))).app (op ⦋n⦌)
    ((tiles F p h z).tile i)) = (push p (R.part d i)).app _ ((R.view d i).app (op ⦋n⦌) (F.toUnion.app (op ⦋n⦌) z))
  rw [tail_app,e]
  exact (congrFun ((push p (R.part d i)).naturality (Span.tailBlock n).op) (z.tile i)).symm

variable {a : naturals ⟶ S}

/-- The mapped spine remembers the same tiles as the given ordinal extension. -/
theorem on_spine (e : inclusion ≫ a = F.seq) :
    inclusion ≫ (a ≫ p) = (image F p h).seq := by
  rw [← Category.assoc,e,seq_image F p h]

theorem spine_image (e : inclusion ≫ a = F.seq) (v : ConeData a n)
    (z : Steps.Witness F n) (hz : Steps.assemble z = (restrict inclusion e).app _ v) :
    Steps.assemble (tiles F p h z) =
      (restrict inclusion (on_spine F p h e)).app _ (applyCone p v) := by
  apply Steps.detect
  intro i
  rw [Steps.raw_assemble]
  have r := Steps.raw_assemble z i
  rw [hz] at r
  exact congrArg (p.app _) r.symm

end GLCFoundations.FilteredField.Capped
