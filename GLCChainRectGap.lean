import GLCChainRectCell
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

/-- Any missing support straddles p, and adjoining p preserves
the old subcomplex on A. -/
structure Pivot (F : Family S) (A : Finset ℕ) (p : ℕ) : Prop where
  mem : p ∈ A
  closed : ∀ {U}, U ⊆ A → F.dom U → F.dom (insert p U)
  across : ∀ {U}, U ⊆ A → ¬ F.dom U → ∃ l ∈ U, ∃ r ∈ U, l < p ∧ p < r

structure Gap (F : Family S) (A : Finset ℕ) (p : ℕ) where
  U : Finset ℕ
  sub : U ⊆ A
  out : ¬ F.dom U
  small : ∀ {B}, B ⊆ A → (insert p B).card < (insert p U).card → F.dom B

variable {F : Family S}

theorem minimal (p : ℕ) (e : ¬ F.dom A) : Nonempty (Gap F A p) := by
  let Q (n : ℕ) := ∃ U ⊆ A, ¬ F.dom U ∧ (insert p U).card = n
  have h : ∃ n, Q n := ⟨_,A,Finset.Subset.refl _,e,rfl⟩
  obtain ⟨U,a,b,c⟩ := Nat.find_spec h
  refine ⟨⟨U,a,b,?_⟩⟩
  intro B s l
  rw [c] at l
  exact of_not_not (fun u => Nat.find_min h l ⟨B,s,u,rfl⟩)

namespace Gap
variable (g : Gap F A p) (d : Pivot F A p)

include d in
theorem sorted :
    ∃ n, ∃ c : Cell (n+2), ∃ i : Fin (n+3),
      c.support = insert p g.U ∧ c.y.down.obj i = p ∧ 0 < i ∧ i < Fin.last (n+2) := by
  let B := insert p g.U
  obtain ⟨l,hl,r,hr,lo,hi⟩ := d.across g.sub g.out
  have m : l ∈ B := Finset.mem_insert_of_mem hl
  have k : p ∈ B := Finset.mem_insert_self _ _
  have q : r ∈ B := Finset.mem_insert_of_mem hr
  have size : 3 ≤ B.card := by
    have z : ({l,p,r} : Finset ℕ) ⊆ B := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨m,k,q⟩
    have v := Finset.card_le_card z
    simpa [lo.ne,hi.ne,(lo.trans hi).ne] using v
  let n := B.card - 3
  have hn : B.card = n + 3 := by unfold n;omega
  let f := B.orderEmbOfFin hn
  have sur (a) (ha : a ∈ B) : ∃ j, f j = a := by
    exact (show a ∈ Set.range f by rw [Finset.range_orderEmbOfFin];exact ha)
  obtain ⟨i,e⟩ := sur _ k
  obtain ⟨u,hu⟩ := sur _ m
  obtain ⟨v,hv⟩ := sur _ q
  have low : u < i := f.lt_iff_lt.mp (by rw [hu,e];exact lo)
  have high : i < v := f.lt_iff_lt.mp (by rw [e,hv];exact hi)
  let y : ComposableArrows ℕ (n+2) := {
    obj := f
    map g := homOfLE (f.monotone (leOfHom g))
    map_id _ := Subsingleton.elim _ _
    map_comp _ _ := Subsingleton.elim _ _ }
  refine ⟨n,⟨ULift.up y,f.strictMono⟩,i,?_,e,(Fin.zero_le _).trans_lt low,high.trans_le (Fin.le_last _)⟩
  ext a
  rw [Cell.support,mem_nodes]
  exact ⟨fun ⟨j,hj⟩ => hj ▸ B.orderEmbOfFin_mem hn j,sur a⟩

end Gap

end GLCFoundations.ChainRect
