import GLCChainRectLabels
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

/-- Even labels are the source diagram. Each internal vertex moves
one slot to the left, in order from the first internal vertex. -/
def label (m i : ℕ) := if 0 < i ∧ i ≤ m then 2*i-1 else 2*i

def row (n m : ℕ) : Cell (n+1) :=
  let f : Fin (n+2) → ℕ := fun i => label m i.val
  have h : StrictMono f := by
    intro i j e
    change label m i.val < label m j.val
    unfold label
    split_ifs <;> omega
  ⟨ULift.up { obj := f
              map := fun v => homOfLE (h.monotone (leOfHom v))
              map_id := fun _ => Subsingleton.elim _ _
              map_comp := fun _ _ => Subsingleton.elim _ _ },h⟩

def old (n m : ℕ) := (row n m).support.filter (fun x => x ≤ label m m ∨ x = 2*(n+1))

variable {m : ℕ}

theorem in_row {x : ℕ} :
    x ∈ (row n m).support ↔ ∃ a : Fin (n+2), label m a.val = x :=
  mem_nodes _ _

theorem in_old {x : ℕ} :
    x ∈ old n m ↔ x ∈ (row n m).support ∧ (x ≤ label m m ∨ x = 2*(n+1)) :=
  Finset.mem_filter

theorem tip_mem (h : m ≤ n) : 2*(n+1) ∈ old n m :=
  in_old.mpr ⟨in_row.mpr ⟨Fin.last _,by rw [Fin.val_last]; unfold label;split <;> omega⟩,.inr rfl⟩

theorem next_slot (h : m < n) :
    Slot (row n m).support (old n m) (label m m) (2*m+1) (2*(m+1)) (2*(n+1)) where
  old _ a := (in_old.mp a).1
  fresh := by
    intro a
    obtain ⟨i,e⟩ := in_row.mp a
    unfold label at e
    split at e <;> omega
  prev := in_old.mpr ⟨in_row.mpr ⟨⟨m,by omega⟩,rfl⟩,.inl le_rfl⟩
  tip := tip_mem h.le
  next := in_row.mpr ⟨⟨m+1,by omega⟩,by change label m (m+1) = _; unfold label;split <;> omega⟩
  fromLeft := by unfold label;split <;> omega
  toRight := by omega
  last := by omega
  left _ b := (in_old.mp b).2
  right := by
    intro x a b
    have q : ¬ x ≤ label m m := fun e => b (in_old.mpr ⟨a,.inl e⟩)
    obtain ⟨i,e⟩ := in_row.mp a
    unfold label at q e
    split_ifs at q e <;> omega

theorem row_sub : (row n (m+1)).support ⊆ insert (2*m+1) (row n m).support := by
  intro x h
  obtain ⟨a,rfl⟩ := in_row.mp h
  rw [Finset.mem_insert]
  by_cases e : a.val = m+1
  · left; unfold label;split <;> omega
  right
  exact in_row.mpr ⟨a, by unfold label;split_ifs <;> omega⟩

theorem old_sub : old n (m+1) ⊆ insert (2*m+1) (old n m) := by
  intro x v
  obtain ⟨a,b⟩ := in_old.mp v
  rcases Finset.mem_insert.mp (row_sub a) with q|q
  · exact Finset.mem_insert.mpr (.inl q)
  rw [Finset.mem_insert]
  by_cases e : x = 2*m+1
  · exact .inl e
  right
  apply in_old.mpr
  refine ⟨q,?_⟩
  obtain ⟨i,h⟩ := in_row.mp q
  unfold label at b h ⊢
  split_ifs at b h ⊢ <;> omega

theorem done (n : ℕ) : (row n n).support ⊆ old n n := by
  intro x a
  refine in_old.mpr ⟨a,?_⟩
  obtain ⟨i,e⟩ := in_row.mp a
  unfold label at e ⊢
  split_ifs at e ⊢ <;> omega

end GLCFoundations.ChainRect
