import GLCUnionFlagRank
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Coverage
variable {X P Y : SSet.{u}} {A B D E : X.Subcomplex} {Q : P.Subcomplex}
variable {s t : SimplexCategoryᵒᵖ}

variable {J : Type u} (B : Finset J → X.Subcomplex)
variable (mono : ∀ {i j}, i ≤ j → B i ≤ B j)
variable (meet : ∀ i j, B i ⊓ B j ≤ B (i ⊓ j))

variable (localExt : ∀ i, Extends A (B i))
include mono meet localExt in
theorem advance [SSet.KanComplex Y] {n : ℕ}
    (ind : ∀ C, Extends A (rank B C n)) (w : Wall A (rank B D (n+1)) Q Y)
    (z : Total (rank B D n) P Y) (hz : Fits (w.down (grows B D n.le_succ)) z) :
    ∃ v : Total (rank B D (n+1)) P Y, Fits w v ∧ Agree v z := by
  let L := {i : Finset J // B i ≤ D ∧ i.card < n+1}
  let K (i : L) := B i.val
  have l (i : L) : K i ≤ rank B D (n+1) :=
    fun _ _ h => ⟨i.val,i.property.1,i.property.2,h⟩
  have solv (i : L) : ∃ g : Total (K i) P Y, Fits (w.down (l i)) g ∧ Agree g z := by
    have he : Extends A (rank B D n ⊓ B i.val) := by
      rw [overlap B mono meet]; exact ind _
    obtain ⟨g,h,e⟩ := adjust (w.down (l i)) inf_le_right (localExt i.val) he
      (down z inf_le_left) (fun {_} x h p a => hz x h.1 p a)
    exact ⟨g,h,fun {_} x r s p => e x r ⟨s,r⟩ p⟩
  choose g hg ag using solv
  have c {t} (x : X.obj t) (h : x ∈ (rank B D (n+1)).obj t) :
      ∃ i, x ∈ (K i).obj t := by
    obtain ⟨i,e,m,r⟩ := h
    exact ⟨⟨i,e,m⟩,r⟩
  have a (i j : L) : Agree (g i) (g j) := fun {t} => by
    by_cases e : i = j
    · subst j;intros;rfl
    intro x h k p
    have u : (i.val ⊓ j.val).card < n := by
      by_contra! hu
      have r := Finset.card_le_card (show i.val ⊓ j.val ≤ i.val from inf_le_left)
      have s := Finset.card_le_card (show i.val ⊓ j.val ≤ j.val from inf_le_right)
      have a := i.property.2
      have b := j.property.2
      exact e (Subtype.ext ((Finset.eq_of_subset_of_card_le
        (show i.val ⊓ j.val ≤ i.val from inf_le_left) (by omega)).symm.trans
        (Finset.eq_of_subset_of_card_le (show i.val ⊓ j.val ≤ j.val from inf_le_right) (by omega))))
    have m : x ∈ (rank B D n).obj t := ⟨_,(mono inf_le_left).trans i.property.1,u,meet _ _ t ⟨h,k⟩⟩
    exact (ag i _ h m p).trans (ag j _ k m p).symm
  obtain ⟨v,h,e⟩ := collect w l c g hg a
  refine ⟨v,h,?_⟩
  intro t x r s p
  obtain ⟨i,hi⟩ := c x r
  exact (e i x r hi p).trans (ag i x hi s p)

end Coverage
end GLCFoundations.Spaces.Subsets
