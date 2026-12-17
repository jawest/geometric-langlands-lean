import GLCRepTest
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sums
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}

abbrev link (i : V.{u} n) := paths (first (n+1)) (bump i)
abbrev atPt (a : (ambient k) _⦋n⦌) (i : V.{u} n) := a.obj (pt i)
abbrev pad (a : (ambient k) _⦋n⦌) := (ambient k).σ 0 a

theorem tail_pad : (ambient k).δ 0 (pad a) = a :=
  congrFun ((ambient k).δ_comp_σ_self (i := (0 : Fin (n+1)))) a

theorem bumped (a : (ambient k) _⦋n⦌) (i : V.{u} n) :
    (pad a).obj (pt (bump i)) = atPt a i := congrArg (fun d => d.obj (pt i)) (tail_pad (a := a))

abbrev onTail (a : (ambient k) _⦋n⦌) (i j : V.{u} n) :
    paths (bump i) (bump j) ⟶ sHom (atPt a i) (atPt a j) :=
  (pad a).map (pt (bump i)) (pt (bump j)) ≫ relabel (bumped a i) (bumped a j)

theorem shifted (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : V.{u} m) :
    act (Span.shift θ) (bump i) = bump (act θ i) := by rfl

theorem tail_surj (b : (paths (bump i) (bump j)).obj t) :
    ∃ c : (paths i j).obj t, (((SimplicialThickening.functor
      (act (SimplexCategory.δ (0 : Fin (n+2))))).map (pt i) (pt j)).app t c) = b := by
  have sh (v : V.{u} n) : act (SimplexCategory.σ 0) (bump v) = v := by
    exact congrArg (fun f : ⦋n⦌ ⟶ ⦋n⦌ => act f v) (SimplexCategory.δ_comp_σ_self (i := (0 : Fin (n+1))))
  refine ⟨(push (act (SimplexCategory.σ 0)) (sh i) (sh j)).app t b,?_⟩
  apply flags_ext
  intro l
  change bump '' _ = _
  rw [push_set,Set.image_image]
  refine (Set.image_congr (g := id) ?_).trans (Set.image_id _)
  intro x hx
  obtain rfl|⟨x,rfl⟩ := Span.split x
  · exact (not_le_of_gt (show first _ < bump i from Fin.succ_pos _) ((b.obj l).left_le _ hx)).elim
  exact congrArg bump (sh x)

end GLCFoundations.FieldStages.Weights.Sums
