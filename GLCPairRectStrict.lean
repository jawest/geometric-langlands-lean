import GLCPairRectPanel
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PairRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

local notation "N" => LinearPost.nerve k

def strictPair (j l : X ⟶ Y) : K ⟶ N where
  app _ x := strict (x.down ⋙ parallelPair j l)
  naturality := by
    intro s t θ
    funext a
    refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
    rw [eqToHom_refl,Category.comp_id]
    rfl

theorem strictPair_edge (j l : X ⟶ Y) (b : Bool) :
    (strictPair j l).app _ (generator b) = edge (if b then l else j) := by
  change strict ((ComposableArrows.mk₁ (branch b)) ⋙ parallelPair j l) =
    strict (ComposableArrows.mk₁ _)
  apply congrArg strict
  cases b <;> exact ComposableArrows.ext₁ rfl rfl
    (by simp only [eqToHom_refl,comp_id,id_comp]; rfl)

theorem match_pair {A B C : Obj k} (j : X ⟶ Y) (l : A ⟶ B) (g : Y ⟶ Z) (h : B ⟶ C)
    (a : (N).δ 0 (triangle j g) = (N).δ 0 (triangle l h))
    (b : (N).δ 1 (triangle j g) = (N).δ 1 (triangle l h)) :
    ∃ r : X ⟶ Y, j ≫ g = r ≫ g ∧ triangle l h = triangle r g := by
  rw [(triangle_faces _ _).2.1,(triangle_faces _ _).2.1] at a
  rw [(triangle_faces _ _).2.2,(triangle_faces _ _).2.2] at b
  have s : Y = B := congrArg (fun t => t.obj (edgePoint 0)) a
  have t : Z = C := congrArg (fun t => t.obj (edgePoint 1)) a
  have v : X = A := congrArg (fun t => t.obj (edgePoint 0)) b
  subst A B C
  obtain rfl := edge_injective a
  exact ⟨l,edge_injective b,rfl⟩

end GLCFoundations.PairRect
