import GLCChainRectStep
import GLCChainRectGrid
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

variable {P : Finset ℕ} {F : Family (LinearPost.nerve k)}

theorem narrow (h : StrictOn F P) (a : F.dom A) (b : B ⊆ P) (c : B ⊆ A) :
    StrictOn (F.trim A a) B := by
  obtain ⟨G,g,l⟩ := h
  refine ⟨G.trim _ ((g _).mpr b),fun _ => Iff.rfl,fun d => Finset.Subset.trans d c,?_⟩
  intro t x d e
  exact l.2 x ((g _).mpr (Finset.Subset.trans d b)) (F.down a e)

def outsideEdge (n : ℕ) : Cell 1 where
  y := ULift.up (ComposableArrows.mk₁ (homOfLE (show 0 ≤ 2*(n+1) from Nat.zero_le _)))
  inc := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (absurd h (by decide)) | exact (show 0 < 2*(n+1) by omega)

theorem old_zero (n : ℕ) : old n 0 = (outsideEdge n).support := by
  ext x
  rw [in_old,show x ∈ (outsideEdge n).support ↔ _ from mem_nodes (outsideEdge n).y x]
  change _ ↔ ∃ i : Fin 2, (outsideEdge n).y.down.obj i = x
  simp only [Fin.exists_fin_succ,Slot.empty,or_false]
  change (_ ∧ (x ≤ 0 ∨ x = 2*(n+1))) ↔ (0 = x ∨ 2*(n+1) = x)
  constructor
  · rintro ⟨_,h⟩; omega
  rintro (rfl|rfl)
  · exact ⟨in_row.mpr ⟨0,rfl⟩,.inl le_rfl⟩
  exact in_old.mp (tip_mem (Nat.zero_le n))

theorem initial (f : FaceOn F (row n 0).support) : StrictOn F (old n 0) := by
  rw [old_zero]
  let c := outsideEdge n
  have h : F.dom c.support := (f _).mpr (by
    change (outsideEdge n).support ⊆ _
    rw [← old_zero]
    exact Finset.filter_subset _ _)
  let a := F.val c.y h
  let D : (ordinary k) _⦋1⦌ := ComposableArrows.mk₁ (arrow a)
  let E := (c.diagram D).map (realize k)
  have e : E.val c.y (Finset.Subset.refl _) = F.val c.y h :=
    (congrArg ((realize k).app _) (c.recover D)).trans (edge_arrow a)
  exact ⟨c.diagram D,fun _ => Iff.rfl,fun g => F.down h g,
    fun x g _ => c.common (F:=F) (G:=E) h (Finset.Subset.refl _) e.symm x g⟩

end GLCFoundations.ChainRect
