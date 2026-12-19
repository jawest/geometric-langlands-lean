import GLCChainRectSplice
import GLCChainRectInsertion
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChainRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open FieldStages.Weights.Telescope.Ordinal
open FieldStages.Weights.Telescope (naturals)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}} {A B U : Finset ℕ} {p j q w : ℕ}

namespace Slot
variable {P : Finset ℕ} (d : Slot A P p j q w)
  {F : Family (LinearPost.nerve k)} (f : FaceOn F A)

abbrev patch := d.block.diagram (DoubleRect.turn (d.input f))

theorem patch_shape : FaceOn (d.patch f) {p,j,q,w} := by
  intro U
  change U ⊆ d.block.support ↔ _
  rw [d.block_nodes]

theorem old_patch : F.Agree (d.patch f) := by
  have h := (f _).mpr d.before_sub
  have b : (d.patch f).dom d.before.support := monotone_nodes d.block.y (SimplexCategory.δ (1 : Fin 4)).op
  have s : F.val d.before.y h = (d.patch f).val d.before.y b :=
    ((d.block.drop_val 1 _).trans (bridge_faces (d.input f)).2.1).symm
  intro t x v l
  apply d.before.common h b s x
  intro i hi
  have a := (d.patch_shape f _).mp l hi
  have r := (f _).mp v hi
  rw [d.before_nodes]
  simp only [Finset.mem_insert,Finset.mem_singleton] at a ⊢
  exact a.imp_right (fun k => k.resolve_left (fun y => d.fresh (y ▸ r)))

theorem new_patch {G : Family (ordinary k)} (u : FaceOn G (insert j P))
    (a : G.dom d.after.support) (z : G.val d.after.y a = d.pair f) :
    (G.map (realize k)).Agree (d.patch f) := by
  have b : (d.patch f).dom d.after.support :=
    monotone_nodes d.block.y (SimplexCategory.δ (2 : Fin 4)).op
  have s : (G.map (realize k)).val d.after.y a = (d.patch f).val d.after.y b :=
    (congrArg ((realize k).app _) z).trans
      ((d.block.drop_val 2 _).trans (bridge_faces (d.input f)).2.2.1).symm
  intro t x v l
  apply d.after.common (F:=G.map (realize k)) a b s x
  intro i hi
  have m := (d.patch_shape f _).mp l hi
  have r := (u _).mp v hi
  have n : i ≠ q := by
    rintro rfl
    exact d.next_out ((Finset.mem_insert.mp r).resolve_left d.toRight.ne.symm)
  rw [d.after_nodes]
  simp only [Finset.mem_insert,Finset.mem_singleton] at m ⊢
  exact m.imp_right (fun z => z.imp_right (fun a => a.resolve_left n))

/-- Straighten the next segment, preserving the old diagram and
hence every face of the previous prefix. The new strict prefix is
obtained over the common tip, including its original long arrows. -/
theorem step (old : StrictOn F P) :
    ∃ L : Family (LinearPost.nerve k), L.dom (insert j A) ∧ F.Extends L ∧
      (d.patch f).Extends L ∧ StrictOn L (insert j P) := by
  letI := LinearPost.quasicategory k
  obtain ⟨G,g,a,b,z⟩ := d.prolong f old
  obtain ⟨L,x,y,v,h⟩ := insert_step d f (G:=G.map (realize k)) g (d.patch_shape f)
    a (d.old_patch f) (d.new_patch f g b z)
  exact ⟨L,h,x,v,G,g,y⟩

end Slot

end GLCFoundations.ChainRect
