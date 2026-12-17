import GLCOutgoingHorn

/-! # The union of all proper substages of a finite stage -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FieldStages.Outgoing
open scoped Classical
variable {L : Type u} {D : Type v} [Category.{w} D] [HasFiniteCoproducts D]
variable (P : L → D) (s : Finset L)

abbrev Proper := {t : Finset L // t < s}

def inclusion : Proper s ⥤ Finset L :=
  (show Monotone (fun t : Proper s => t.val) from fun _ _ h => h).functor

/-- Coordinates visible at some strict predecessor. -/
def visible : Finset L := s.filter (fun j => ({j} : Finset L) < s)

theorem visible_le : visible s ≤ s := Finset.filter_subset _ _

theorem le_visible (t : Proper s) : t.val ≤ visible s := by
  intro j hj
  exact Finset.mem_filter.mpr ⟨le_of_lt t.property hj,
    lt_of_le_of_lt (Finset.singleton_subset_iff.mpr hj) t.property⟩

theorem visible_eq (e : 1 < s.card) : visible s = s := by
  apply le_antisymm (visible_le s)
  intro j hj
  refine Finset.mem_filter.mpr ⟨hj,lt_of_le_of_ne (Finset.singleton_subset_iff.mpr hj) ?_⟩
  intro h
  rw [← h,Finset.card_singleton] at e
  exact lt_irrefl _ e

abbrev point (j : visible s) : Proper s :=
  ⟨{j.val},(Finset.mem_filter.mp j.property).2⟩

abbrev cover := inclusion s ⋙ diagram P

def boundary : Cocone (cover P s) where
  pt := (diagram P).obj (visible s)
  ι := {
    app := fun t => (diagram P).map (homOfLE (le_visible s t))
    naturality := by
      intro t u f
      erw [Category.comp_id]
      change (diagram P).map ((inclusion s).map f) ≫ _ = _
      rw [← (diagram P).map_comp]
      exact congrArg ((diagram P).map) (Subsingleton.elim _ _) }

def boundaryLeg (c : Cocone (cover P s)) (j : visible s) : P j.val ⟶ c.pt :=
  leg P (point s j).val ⟨j.val,Finset.mem_singleton_self _⟩ ≫ c.ι.app (point s j)

theorem boundary_at (c : Cocone (cover P s)) (t : Proper s) (j : t.val) :
    leg P t.val j ≫ c.ι.app t = boundaryLeg P s c ⟨j.val,le_visible s t j.property⟩ := by
  let i : visible s := ⟨j.val,le_visible s t j.property⟩
  let f : point s i ⟶ t := homOfLE (Finset.singleton_subset_iff.mpr j.property)
  unfold boundaryLeg
  rw [← c.w f,← assoc]
  change _ = (leg P (point s i).val ⟨i.val,Finset.mem_singleton_self _⟩ ≫
    (diagram P).map ((inclusion s).map f)) ≫ _
  rw [transition]
  rfl

def boundaryColimit : IsColimit (boundary P s) where
  desc c := Sigma.desc (boundaryLeg P s c)
  fac c t := by
    apply Sigma.hom_ext
    intro j
    change leg P t.val j ≫ (diagram P).map (homOfLE (le_visible s t)) ≫ _ =
      leg P t.val j ≫ c.ι.app t
    rw [← assoc,transition,boundary_at]
    exact Sigma.ι_desc _ _
  uniq c f e := by
    apply Sigma.hom_ext
    intro j
    rw [Sigma.ι_desc,boundaryLeg,← e,← assoc]
    change _ = (leg P (point s j).val ⟨j.val,Finset.mem_singleton_self _⟩ ≫
      (diagram P).map (homOfLE (le_visible s (point s j)))) ≫ _
    rw [transition]

end GLCFoundations.FieldStages.Outgoing
