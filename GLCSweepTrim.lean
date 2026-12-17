import GLCSweepValues

/-! # Factor a path flag at two vertices present throughout -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {p q n m l r : ℕ} {i i' : V.{u} p} {j j' : V.{u} n}
  {x y : V.{u} m} {t s : SimplexCategoryᵒᵖ}
open Right.Prism

variable (a : (cross i j).obj t) {u : V.{u} p} {v : V.{u} n}
variable (h : L n u ∈ (a.obj 0).I) (g : R p v ∈ (a.obj 0).I)

theorem persists {z : V.{u} (n+p+1)} (hz : z ∈ (a.obj 0).I) (b : Fin (t.unop.len+1)) :
    z ∈ (a.obj b).I := (a.map (homOfLE (Fin.zero_le b))).1.1 hz

include h in
def pre : (paths (L n i) (L n u)).obj t where
  obj b := {
    I := (a.obj b).I ∩ Set.Iic (L n u)
    left := ⟨(a.obj b).left,(a.obj 0).left_le _ h⟩
    right := ⟨persists a h b,le_refl (L n u)⟩
    left_le := fun _ hx => (a.obj b).left_le _ hx.1
    le_right := fun _ hx => hx.2 }
  map f := ⟨⟨fun _ hx => ⟨(a.map f).1.1 hx.1,hx.2⟩⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

include g in
def post : (paths (R p v) (R p j)).obj t where
  obj b := {
    I := (a.obj b).I ∩ Set.Ici (R p v)
    right := ⟨(a.obj b).right,(a.obj 0).le_right _ g⟩
    left := ⟨persists a g b,le_refl (R p v)⟩
    left_le := fun _ hx => hx.2
    le_right := fun _ hx => (a.obj b).le_right _ hx.1 }
  map f := ⟨⟨fun _ hx => ⟨(a.map f).1.1 hx.1,hx.2⟩⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

include h g in
def core : (cross u v).obj t where
  obj b := {
    I := (a.obj b).I ∩ Set.Icc (L n u) (R p v)
    left := ⟨persists a h b,le_rfl,(sep _ _).le⟩
    right := ⟨persists a g b,(sep _ _).le,le_rfl⟩
    left_le := fun _ hx => hx.2.1
    le_right := fun _ hx => hx.2.2 }
  map f := ⟨⟨fun _ hx => ⟨(a.map f).1.1 hx.1,hx.2⟩⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem factor : Right.join (pre a h) (Right.join (core a h g) (post a g)) = a := by
  apply flags_ext
  intro b
  ext z
  constructor
  · rintro (hz|hz|hz) <;> exact hz.1
  intro hz
  rcases le_total z (L n u) with e|e
  · exact .inl ⟨hz,e⟩
  rcases le_total z (R p v) with l|l
  · exact .inr (.inl ⟨hz,e,l⟩)
  exact .inr (.inr ⟨hz,l⟩)

end GLCFoundations.FieldStages.Weights.Sweep
