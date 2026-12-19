import GLCChainRectPatch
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

variable {P : Finset ℕ}

def Cell.drop (c : Cell (n+1)) (i : Fin (n+2)) : Cell n where
  y := naturals.δ i c.y
  inc := c.inc.comp (Fin.strictMono_succAbove i)

theorem Cell.drop_val (c : Cell (n+1)) (i : Fin (n+2)) (z : S _⦋n+1⦌) :
    (c.diagram z).val (c.drop i).y (monotone_nodes c.y (SimplexCategory.δ i).op) = S.δ i z :=
  c.value z (monotone_nodes c.y (SimplexCategory.δ i).op) (SimplexCategory.δ i) rfl

namespace Slot
variable (d : Slot A P p j q w)

def block : Cell 3 where
  y := ULift.up (ComposableArrows.mk₃ (homOfLE d.fromLeft.le) (homOfLE d.toRight.le)
    (homOfLE d.last.le))
  inc := by
    have hj := d.fromLeft
    have hq := d.toRight
    have hw := d.last
    intro a b h
    fin_cases a <;> fin_cases b <;> first | exact (absurd h (by decide)) | exact hj | exact hq | exact hw | exact hj.trans hq | exact hq.trans hw | exact hj.trans (hq.trans hw)

abbrev before := d.block.drop 1
abbrev after := d.block.drop 2
abbrev rim := d.before.drop 1

theorem rim_eq : d.rim.y = (d.after.drop 1).y :=
  (naturals.δ_comp_δ_apply (i:=1) (j:=1) (by decide) d.block.y).symm

theorem empty (P : Fin 0 → Prop) : (∃ i, P i) ↔ False :=
  ⟨fun ⟨i,_⟩ => Fin.elim0 i,False.elim⟩

theorem block_nodes : d.block.support = {p,j,q,w} := by
  ext a
  rw [Cell.support,mem_nodes]
  change (∃ i : Fin 4, d.block.y.down.obj i = a) ↔ _
  simp only [Fin.exists_fin_succ, empty,or_false,Finset.mem_insert,Finset.mem_singleton]
  change (p = a ∨ j = a ∨ q = a ∨ w = a) ↔ _
  simp only [eq_comm]

theorem before_nodes : d.before.support = {p,q,w} := by
  ext a
  rw [Cell.support,mem_nodes]
  change (∃ i : Fin 3, d.before.y.down.obj i = a) ↔ _
  simp only [Fin.exists_fin_succ, empty,or_false,Finset.mem_insert,Finset.mem_singleton]
  change (p = a ∨ q = a ∨ w = a) ↔ _
  simp only [eq_comm]

theorem after_nodes : d.after.support = {p,j,w} := by
  ext a
  rw [Cell.support,mem_nodes]
  change (∃ i : Fin 3, d.after.y.down.obj i = a) ↔ _
  simp only [Fin.exists_fin_succ, empty,or_false,Finset.mem_insert,Finset.mem_singleton]
  change (p = a ∨ j = a ∨ w = a) ↔ _
  simp only [eq_comm]

theorem rim_nodes : d.rim.support = {p,w} := by
  ext a
  rw [Cell.support,mem_nodes]
  change (∃ i : Fin 2, d.rim.y.down.obj i = a) ↔ _
  simp only [Fin.exists_fin_succ, empty,or_false,Finset.mem_insert,Finset.mem_singleton]
  change (p = a ∨ w = a) ↔ _
  simp only [eq_comm]

end Slot

end GLCFoundations.ChainRect
