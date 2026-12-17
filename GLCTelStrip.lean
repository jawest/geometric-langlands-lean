import GLCSumTest

/-! A mixed simplex over an arrow has one long interval for each vertex of the parameter simplex. Its two ends omit and include the middle vertex. The film law keeps all postcompositions inside the parameter block. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
open Sums
open PathExtension EndpointPath

abbrev upPath (b : (paths i j).obj t) : (paths (bump i) (bump j)).obj t :=
  (((SimplicialThickening.functor (act (SimplexCategory.δ (0 : Fin (n+2))))).map (pt i) (pt j)).app t b)

theorem lift_tail (x : Cell a X) (c : (paths i j).obj t) :
    Right.move (x.node i) (x.node j)
      ((onTail x.val (bump i) (bump j)).app t (upPath (upPath c))) =
        (onTail a i j).app t (upPath c) := by
  have aux {m} (d : (ambient k) _⦋m⦌) {v w : V.{u} m} (b : (paths v w).obj t) :
      (onTail d v w).app t (upPath b) = (d.map _ _).app t b :=
    same_val (x := v) (y := w) tail_pad (bumped d v) (bumped d w) rfl rfl b
  rw [aux,x.terminal]

@[ext] structure Film (a : (ambient k) _⦋n⦌) (X : Ch k) where
  run : ∀ i : V.{u} n, link (bump i) ⟶ sHom X (atPt a i)
  law : ∀ {i j : V.{u} n} {t} (b : (link (bump i)).obj t)
    (c : (paths (bump i) (bump j)).obj t),
    (run j).app t (Right.join b (upPath c)) =
      (sHomComp _ _ _).app t ((run i).app t b,(onTail a i j).app t c)

abbrev start (b : (link i).obj t) : (link (bump i)).obj t :=
  Cell.pushed (SimplexCategory.δ (0 : Fin (n+2))) b
abbrev finish (b : (link i).obj t) : (link (bump i)).obj t :=
  Right.join (stem n t) (upPath b)

theorem lift_tail_all (x : Cell a X) (c : (paths (bump i) (bump j)).obj t) :
    Right.move (x.node i) (x.node j)
      ((onTail x.val (bump i) (bump j)).app t (upPath c)) = (onTail a i j).app t c := by
  obtain ⟨c,rfl⟩ := tail_surj c
  exact lift_tail x c
end GLCFoundations.FieldStages.Weights.Telescope
