import GLCSupportTest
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
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} n}

/-- A mixed path has independent base and parameter flags. The artificial
last (resp. first) vertex is discarded when splicing the two flags. -/
def splice (b : (Right.leg i).obj t) (c : (link j).obj t) : (cross i j).obj t where
  obj r := {
    I := {z | (∃ x : V p, old x ∈ (b.obj r).I ∧ L n x = z) ∨
              (∃ y : V n, bump y ∈ (c.obj r).I ∧ R p y = z)}
    left := .inl ⟨i,(b.obj r).left,rfl⟩
    right := .inr ⟨j,(c.obj r).right,rfl⟩
    left_le := by
      rintro _ (⟨x,h,rfl⟩|⟨y,_,rfl⟩)
      · exact L_le.mpr ((b.obj r).left_le _ h)
      exact (sep _ _).le
    le_right := by
      rintro _ (⟨x,_,rfl⟩|⟨y,h,rfl⟩)
      · exact (sep _ _).le
      exact R_le.mpr (Fin.succ_le_succ_iff.mp ((c.obj r).le_right _ h)) }
  map f := by
    refine ⟨⟨?_⟩⟩
    rintro _ (⟨x,h,rfl⟩|⟨y,h,rfl⟩)
    · exact .inl ⟨x,(b.map f).1.1 h,rfl⟩
    exact .inr ⟨y,(c.map f).1.1 h,rfl⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem spliceL (b : (Right.leg i).obj t) (c : (link j).obj t) (r) (x : V.{u} p) :
    L n x ∈ ((splice b c).obj r).I ↔ old x ∈ (b.obj r).I := by
  refine ⟨?_,fun h => .inl ⟨x,h,rfl⟩⟩
  rintro (⟨y,h,e⟩|⟨z,_,e⟩)
  · exact uniqueL e ▸ h
  exact (ne_of_lt (sep x z) e.symm).elim

theorem spliceR (b : (Right.leg i).obj t) (c : (link j).obj t) (r) (y : V.{u} n) :
    R p y ∈ ((splice b c).obj r).I ↔ bump y ∈ (c.obj r).I := by
  refine ⟨?_,fun h => .inr ⟨y,h,rfl⟩⟩
  rintro (⟨x,_,e⟩|⟨z,h,e⟩)
  · exact (ne_of_lt (sep x y) e).elim
  exact uniqueR e ▸ h

def sides (a : (cross i j).obj t) : (Right.leg i).obj t × (link j).obj t :=
  ({ obj := fun r => {
       I := {z | z = endPt p ∨ ∃ x, L n x ∈ (a.obj r).I ∧ old x = z}
       left := .inr ⟨_,(a.obj r).left,rfl⟩
       right := .inl rfl
       left_le := by
         rintro _ (rfl|⟨x,h,rfl⟩)
         · exact le_end _
         exact (show i ≤ x from L_le.mp ((a.obj r).left_le _ h))
       le_right := fun _ _ => le_end _ }
     map := fun f => ⟨⟨by
       rintro _ (rfl|⟨x,h,rfl⟩)
       · exact .inl rfl
       exact .inr ⟨x,(a.map f).1.1 h,rfl⟩⟩⟩
     map_id := fun _ => Subsingleton.elim _ _
     map_comp := fun _ _ => Subsingleton.elim _ _ },
   { obj := fun r => {
       I := {z | z = first _ ∨ ∃ y, R p y ∈ (a.obj r).I ∧ bump y = z}
       left := .inl rfl
       right := .inr ⟨_,(a.obj r).right,rfl⟩
       left_le := fun _ _ => Fin.zero_le _
       le_right := by
         rintro _ (rfl|⟨x,h,rfl⟩)
         · exact Fin.zero_le _
         exact Fin.succ_le_succ_iff.mpr (R_le.mp ((a.obj r).le_right _ h)) }
     map := fun f => ⟨⟨by
       rintro _ (rfl|⟨x,h,rfl⟩)
       · exact .inl rfl
       exact .inr ⟨x,(a.map f).1.1 h,rfl⟩⟩⟩
     map_id := fun _ => Subsingleton.elim _ _
     map_comp := fun _ _ => Subsingleton.elim _ _ })


theorem old_inj {x y : V.{u} p} (e : old x = old y) : x = y :=
  ULift.ext _ _ (Fin.ext (congrArg (fun v => v.down.val) e))

theorem splice_sides (a : (cross i j).obj t) :
    splice (sides a).1 (sides a).2 = a := by
  apply flags_ext
  intro r
  ext z
  obtain ⟨x,rfl⟩|⟨y,rfl⟩ := split z
  · rw [spliceL]
    refine ⟨?_,fun h => .inr ⟨x,h,rfl⟩⟩
    rintro (e|⟨v,h,e⟩)
    · exact (old_ne _ e).elim
    exact old_inj e ▸ h
  rw [spliceR]
  refine ⟨?_,fun h => .inr ⟨y,h,rfl⟩⟩
  rintro (e|⟨v,h,e⟩)
  · exact (Bridge.first_ne _ e.symm).elim
  exact Bridge.bump_inj e ▸ h

theorem sides_splice (b : (Right.leg i).obj t) (c : (link j).obj t) :
    sides (splice b c) = (b,c) := by
  apply Prod.ext <;> apply flags_ext <;> intro r <;> ext z
  · constructor
    · rintro (rfl|⟨x,h,rfl⟩)
      · exact (b.obj r).right
      exact (spliceL b c r x).mp h
    intro h
    obtain ⟨x,rfl⟩|rfl := casesPt z
    · exact .inr ⟨x,(spliceL b c r x).mpr h,rfl⟩
    exact .inl rfl
  constructor
  · rintro (rfl|⟨x,h,rfl⟩)
    · exact (c.obj r).left
    exact (spliceR b c r x).mp h
  intro h
  obtain rfl|⟨y,rfl⟩ := Span.split z
  · exact .inl rfl
  exact .inr ⟨y,(spliceR b c r y).mpr h,rfl⟩

def splitIso (i : V.{u} p) (j : V.{u} n) : cross i j ≅ Right.leg i ⊗ link j where
  hom := { app := fun _ a => sides a, naturality := fun _ _ _ => rfl }
  inv := { app := fun _ a => splice a.1 a.2, naturality := fun _ _ _ => rfl }
  hom_inv_id := NatTrans.ext (funext fun _ => funext splice_sides)
  inv_hom_id := NatTrans.ext (funext fun _ => funext fun x => sides_splice x.1 x.2)

end GLCFoundations.Spaces.Subsets
