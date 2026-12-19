import GLCChainRectHorn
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

variable {F : Family S}

def missing (F : Family S) (A : Finset ℕ) := A.powerset.filter (fun U => ¬ F.dom U)

/-- Fill every support in A relative to the given data, using one
inner horn for each minimal missing support with p adjoined. -/
theorem saturate [SSet.Quasicategory S] {F : Family S} (d : Pivot F A p) :
    ∃ G : Family S, F.Extends G ∧ G.dom A ∧ ∀ {U}, G.dom U → F.dom U ∨ U ⊆ A := by
  by_cases h : F.dom A
  · exact ⟨F,.refl _,h,fun b => .inl b⟩
  obtain ⟨g⟩ := minimal p h
  obtain ⟨n,c,i,s,v,lo,hi⟩ := g.sorted d
  obtain ⟨z,e⟩ := g.append d c s v lo hi
  let G := F.merge (c.diagram z) e
  have l : F.Extends G := Family.merge_left e
  have piv : Pivot G A p := by
    refine ⟨d.mem,?_,fun b o => d.across b (fun a => o (l.1 a))⟩
    intro U sub u
    rcases u with u|u
    · exact .inl (d.closed sub u)
    exact .inr (Finset.insert_subset (show p ∈ c.support by rw [s]; simp) u)
  have decrease : (missing G A).card < (missing F A).card := by
    apply Finset.card_lt_card
    constructor
    · intro U a
      obtain ⟨b,u⟩ := Finset.mem_filter.mp a
      exact Finset.mem_filter.mpr ⟨b,fun j => u (l.1 j)⟩
    intro co
    have b := (Finset.mem_filter.mp (co (show g.U ∈ missing F A from
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr g.sub,g.out⟩))).2
    exact b (.inr (show g.U ⊆ c.support by rw [s];exact Finset.subset_insert _ _))
  obtain ⟨H,j,a,b⟩ := saturate piv
  refine ⟨H,l.trans j,a,?_⟩
  intro U m
  rcases b m with u|u
  · rcases u with y|y
    · exact .inl y
    exact .inr (Finset.Subset.trans y (show c.support ⊆ A by rw [s];exact Finset.insert_subset d.mem g.sub))
  exact .inr u
termination_by (missing F A).card

end GLCFoundations.ChainRect
