import GLCSweepExt

/-! # Assembly data for a fixed parameter simplex -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q l r : ℕ}
variable (c : (fiber T X) _⦋n⦌) (d : StringOf X p)
  {i i' : V.{u} p} {j j' : V.{u} n}

structure Recipe (n : ℕ) where
  map : ∀ {p} (d : StringOf X p) (i : V.{u} p) (j : V.{u} n), cross i j ⟶ sHom (stage X d i) T
  before : ∀ {p} (d : StringOf X p) {i i' : V.{u} p} {j : V.{u} n} {t : SimplexCategoryᵒᵖ}
    (b : (paths (L n i') (L n i)).obj t) (a : (cross i j).obj t),
    (map d i' j).app t (Right.join b a) =
      ((BK.spaces T X).map (arrow X d b).op).app t ((map d i j).app t a)
  after : ∀ {p} (d : StringOf X p) {i : V.{u} p} {j j' : V.{u} n} {t : SimplexCategoryᵒᵖ}
    (a : (cross i j).obj t) (b : (paths (R p j) (R p j')).obj t),
    (map d i j').app t (Right.join a b) = (map d i j).app t a

variable (z : Recipe T X n)

abbrev eval (a : (cross i j).obj t) : (M T X (atStage X d i)).obj t := (z.map d i j).app t a

def Compatible (w : Recipe T X m) (g : ⦋m⦌ ⟶ ⦋n⦌) : Prop :=
  ∀ {p q} (d : StringOf X p) (f : ⦋q⦌ ⟶ ⦋p⦌) {i : V.{u} q} {j : V.{u} m}
    {t : SimplexCategoryᵒᵖ} (a : (cross i j).obj t),
    eval T X (res X d f) w a =
      eval T X d z ((push (act (both f g)) (moveL f g i) (moveR f g j)).app t a)

end GLCFoundations.FieldStages.Weights.Sweep
