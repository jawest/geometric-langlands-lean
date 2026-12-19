import GLCBranchRectResult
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

/-- Restrict both comparisons along the same walking pair, without
repeating the horn choices, even when the two labels coincide. -/
theorem restrict_pair {d : K.{u+1} J ⟶ LinearPost.nerve k} (c : ConeData d 1)
    (p : Steps (input c)) (F : K J ⟶ mixed N 2) (H : K J ⊗ Δ[1] ⟶ mixed N 1)
    (a : ∀ i, F.app _ (generator i) = p.target i)
    (e : ∀ i, (leg i ▷ (Δ[1] : SSet.{u+1})) ≫ H = panel (S:=mixed N 1) p.source i)
    (f : Bool → J) :
    ∃ u : PairRect.K ⟶ K.{u+1} J, EqualRect.read (u ≫ c.cells) = (input c).cell ∘ f ∧
      (∀ b, (u ≫ F).app _ (PairRect.generator b) = (p.pair f).target b) ∧
      ∀ b, (PairRect.leg b ▷ (Δ[1] : SSet.{u+1})) ≫ (u ▷ _) ≫ H =
        EqualRect.foldPanel (S:=mixed N 1) (p.pair f).source b := by
  obtain ⟨u,v⟩ := EqualRect.degenerate (S:=K.{u+1} J) (generator ∘ f) (by
    intro b l j
    fin_cases j
    · exact (vertices (𝟙 (K J)) (f b)).1.trans (vertices (𝟙 (K J)) (f l)).1.symm
    exact (vertices (𝟙 (K J)) (f b)).2.trans (vertices (𝟙 (K J)) (f l)).2.symm)
  refine ⟨u,funext (fun b => congrArg (c.cells.app _) (v b)),fun b =>
    (congrArg (F.app _) (v b)).trans (a (f b)),fun b => ?_⟩
  have l : PairRect.leg b ≫ u = leg (f b) := by
    apply yonedaEquiv.injective
    unfold PairRect.leg leg
    rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact v b
  rw [← assoc,← MonoidalCategory.comp_whiskerRight,l]
  exact e (f b)

end GLCFoundations.BranchRect
