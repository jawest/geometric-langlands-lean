import GLCOrdSupport

/-! Among missing strings, minimize the length of the interval first.
Deleting its minimum shortens the interval. Deleting any other vertex
except the pivot reduces the enlarged support or shortens the interval. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Ordinal
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly Cocones.Lifting
open SimplicialModule.Boundary
variable {n m l : ℕ} {s t : SimplexCategoryᵒᵖ} {S K E : SSet.{u}}

variable {D : naturals.{u}.Subcomplex}

/-- First minimize interval length, then the number of vertices
after adjoining the designated interior vertex. -/
structure Gap (D : naturals.{u}.Subcomplex) where
  t : SimplexCategoryᵒᵖ
  x : Word.{u} t
  out : x ∉ D.obj t
  wide : 1 < width x
  smaller : ∀ {s} (z : Word s), width z < width x ∨
    (width z = width x ∧ (tile z).card < (tile x).card) → z ∈ D.obj s

theorem firstGap (base : Subpresheaf.range inclusion ≤ D)
    (miss : ∃ s, ∃ x : Word s, x ∉ D.obj s) : Nonempty (Gap D) := by
  let B (l : ℕ) := ∃ t, ∃ y : Word t, y ∉ D.obj t ∧ width y = l
  have hB : ∃ l, B l := by
    obtain ⟨s,x,hx⟩ := miss
    exact ⟨_,s,x,hx,rfl⟩
  let Q (r : ℕ) := ∃ t, ∃ y : Word t, y ∉ D.obj t ∧ width y = Nat.find hB ∧ (tile y).card = r
  have hQ : ∃ r, Q r := by
    obtain ⟨s,x,hx,e⟩ := Nat.find_spec hB
    exact ⟨_,s,x,hx,e,rfl⟩
  obtain ⟨t,x,hx,w,r⟩ := Nat.find_spec hQ
  refine ⟨⟨t,x,hx,lt_of_not_ge (fun h => hx (base _ ((narrow x).mpr h))),?_⟩⟩
  intro s z e
  by_contra h
  rw [w,r] at e
  rcases e with e|⟨l,e⟩
  · exact Nat.find_min hB e ⟨s,z,h,rfl⟩
  exact Nat.find_min hQ e ⟨s,z,h,l,rfl⟩

namespace Gap
variable (g : Gap D)

theorem old {z : Word s} (sub : nodes z ⊆ tile g.x) {a : ℕ}
    (ha : a ∈ tile g.x) (ne : a ≠ startVal g.x+1) (out : a ∉ nodes z) : z ∈ D.obj s := by
  have l := (tile_bounds (x := g.x) (sub (start_mem z))).1
  have r := (tile_bounds (x := g.x) (sub (end_mem z))).2
  have w := g.wide
  apply g.smaller
  by_cases h : width z < width g.x
  · exact .inl h
  unfold width at *
  have e : startVal z = startVal g.x := by omega
  refine .inr ⟨by omega,Finset.card_lt_card ⟨?_,?_⟩⟩
  · rw [tile,e]
    exact Finset.insert_subset (Finset.mem_insert_self _ _) sub
  intro k
  exact out ((Finset.mem_insert.mp (k ha)).resolve_left (e ▸ ne))

theorem avoid (cl : Closed D) {z : Word s} (hz : z ∈ D.obj s)
    (sub : nodes z ⊆ tile g.x) : ∃ a ∈ tile g.x, a ≠ startVal g.x+1 ∧ a ∉ nodes z := by
  by_contra! h
  have h₀ : startVal g.x ∈ nodes z := h _ (contained _ (start_mem _)) (by omega)
  have e := le_antisymm (bounds (x := z) h₀).1 (tile_bounds (x := g.x) (sub (start_mem z))).1
  apply g.out
  apply cl hz
  intro a ha
  rw [tile,e,Finset.mem_insert]
  exact or_iff_not_imp_left.mpr (h a (contained _ ha))
end Gap

end GLCFoundations.FieldStages.Weights.Telescope.Ordinal
