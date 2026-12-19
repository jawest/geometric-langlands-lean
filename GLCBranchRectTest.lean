import GLCBranchRectRestrict
import GLCBranchRectSample
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.BranchRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}} {J : Type}
open WalkingParallelFamily (one zero)

open PairRect (atTime)
namespace Sample
local notation "N" => LinearPost.nerve ℚ

/-- Three distinct strict arrows, two coinciding original arrows,
three different nonconstant tracks and a single equalizing leg. -/
theorem regression :
    ∃ (d : K (Fin 3) ⟶ N) (c : ConeData d 1) (p : Steps (input c))
      (F : K (Fin 3) ⟶ mixed N 2) (H : K (Fin 3) ⊗ Δ[1] ⟶ mixed N 1),
      input c = tiles ∧ Function.Injective p.j ∧
      (∀ i, p.j i ≫ p.fork.π = p.a) ∧
      F ≫ reindex N (SimplexCategory.δ (0 : Fin 3)) = c.cells ∧
      atTime _ 1 ≫ H = F ≫ reindex N (SimplexCategory.δ (1 : Fin 3)) ∧
      Matches (atTime _ 0 ≫ H) (triangle p.a p.h) (triangle p.fork.π p.h) p.bottom ∧
      H ≫ apex N 1 = Cocones.fixed _ (edge p.h) ∧
      (N).δ 0 c.tip = vertex p.D := by
  obtain ⟨d,c,q⟩ := realize tiles
  obtain ⟨p,F,H,a,_,b,e,_,u,v,_,_,_⟩ := rectify c
  exact ⟨d,c,p,F,H,q,faithful separates q p,p.equalizes,a,b,e,u,v⟩

end Sample

end GLCFoundations.BranchRect
