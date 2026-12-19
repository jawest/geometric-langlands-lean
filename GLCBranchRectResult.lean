import GLCBranchRectApex
import GLCBranchRectStrict
import GLCBranchRectSweep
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
local notation "N" => LinearPost.nerve k

/-- Rectify an edge of the full cocone category over a parallel
family. The strict cotrident is followed by the separate arrow h.
The first comparison replaces the cotrident point. The second
changes the common target of the parallel arrows over a fixed tail. -/
theorem rectify {d : K.{u+1} J ⟶ LinearPost.nerve k} (c : ConeData d 1) :
    ∃ (p : Steps (input c)) (F : K J ⟶ mixed N 2) (H : K J ⊗ Δ[1] ⟶ mixed N 1),
      F ≫ reindex N (SimplexCategory.δ (0 : Fin 3)) = c.cells ∧
      F ≫ apex N 2 = Cocones.fixed _ (PairRect.corner c.tip) ∧
      atTime _ 1 ≫ H = F ≫ reindex N (SimplexCategory.δ (1 : Fin 3)) ∧
      Matches (atTime _ 0 ≫ H) (triangle p.a p.h) (triangle p.fork.π p.h) p.bottom ∧
      (atTime _ 0 ≫ H) ≫ diagram N 1 = strictFamily p.j ∧
      H ≫ apex N 1 = Cocones.fixed _ (edge p.h) ∧
      (N).δ 0 c.tip = vertex p.D ∧
      (∀ i, F.app _ (generator i) = p.target i) ∧
      yonedaEquiv (column Δ[1] one ≫ H) = (show (mixed N 1) _⦋1⦌ from p.wall) ∧
      ∀ i, (leg i ▷ (Δ[1] : SSet.{u+1})) ≫ H = panel (S:=mixed N 1) p.source i := by
  obtain ⟨p⟩ := assemble (input c)
  obtain ⟨F,f,l,r,a,m⟩ := p.target_comparison
  obtain ⟨H,b,e,w,z⟩ := p.sweep _ m
  obtain ⟨v,q⟩ := strict_base p e
  exact ⟨p,F,H,a,first_tail (c:=c) l r,b,e,v,constant_on_time _ ((assoc _ _ _).symm.trans q),
    last p,f,w,z⟩

/-- Recover the ordinary cocone equation even for repeated labels. -/
theorem Steps.common {T : Input J (LinearPost.nerve k)} (p : Steps T) (i j : J) :
    p.j i ≫ p.fork.π = p.j j ≫ p.fork.π := (p.equalizes i).trans (p.equalizes j).symm

end GLCFoundations.BranchRect
