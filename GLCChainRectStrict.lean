import GLCChainRectLabels
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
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

abbrev ordinary (k : Type u) [Field k] := CategoryTheory.nerve (Obj k)
abbrev realize (k : Type u) [Field k] := CoherentNerve.comparison (Obj k)

def StrictOn (F : Family (LinearPost.nerve k)) (P : Finset ℕ) :=
  ∃ E : Family (ordinary k), FaceOn E P ∧ (E.map (realize k)).Extends F

theorem witness {F : Family (LinearPost.nerve k)} (h : StrictOn F A)
    (c : Cell n) (a : c.support ⊆ A) (b : F.dom c.support) :
    ∃ D : ComposableArrows (Obj k) n, F.val c.y b = strict D := by
  obtain ⟨E,v,l⟩ := h
  exact ⟨E.val c.y ((v _).mpr a),l.2 _ ((v _).mpr a) b⟩

theorem faithful_edge {x y : (ordinary k) _⦋1⦌} (e : strict x = strict y) : x = y := by
  obtain ⟨X,Y,f,rfl⟩ := ComposableArrows.mk₁_surjective x
  obtain ⟨X',Y',g,rfl⟩ := ComposableArrows.mk₁_surjective y
  change edge f = edge g at e
  have l : X = X' := congrArg (fun z => z.obj (edgePoint 0)) e
  have r : Y = Y' := congrArg (fun z => z.obj (edgePoint 1)) e
  subst X' Y'
  rw [edge_injective e]

namespace Slot
variable {P : Finset ℕ} (d : Slot A P p j q w)

theorem before_sub : d.before.support ⊆ A := by
  rw [d.before_nodes,Finset.insert_subset_iff,Finset.insert_subset_iff,Finset.singleton_subset_iff]
  exact ⟨d.old d.prev,d.next,d.old d.tip⟩

theorem after_sub : d.after.support ⊆ insert j P := by
  rw [d.after_nodes]
  simp [Finset.insert_subset_iff,d.prev,d.tip]

theorem rim_sub : d.rim.support ⊆ P := by
  rw [d.rim_nodes]
  simp [Finset.insert_subset_iff,d.prev,d.tip]

theorem rim_after : d.rim.support ⊆ d.after.support := by
  rw [d.rim_nodes,d.after_nodes]
  simp [Finset.insert_subset_iff]

include d in
theorem prior (x : Word.{0} t) (a : nodes x ⊆ A) (b : nodes x ⊆ insert j P) :
    nodes x ⊆ P := fun _ h =>
  (Finset.mem_insert.mp (b h)).resolve_left (fun e => d.fresh (e ▸ a h))

include d in
theorem next_out : q ∉ P := by
  intro h
  rcases d.left q h with h|h
  · exact (not_le.mpr (d.fromLeft.trans d.toRight)) h
  exact d.last.ne h

end Slot

end GLCFoundations.ChainRect
