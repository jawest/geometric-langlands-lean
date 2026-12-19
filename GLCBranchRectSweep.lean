import GLCBranchRectTarget
import GLCBranchRectPanels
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

local notation "N" => LinearPost.nerve k
open PairRect (atTime)
open EqualRect (wide face panel_faces)

namespace Steps
variable {T : Input J (LinearPost.nerve k)} (p : Steps T)

theorem sweep (M : K J ⟶ mixed N 1)
    (m : Matches M (triangle p.a p.h) (triangle p.g p.h) p.middle) :
    ∃ H : K J ⊗ Δ[1] ⟶ mixed N 1,
      atTime _ 1 ≫ H = M ∧
      Matches (atTime _ 0 ≫ H) (triangle p.a p.h) (triangle p.fork.π p.h) p.bottom ∧
      yonedaEquiv (column Δ[1] one ≫ H) = (show (mixed N 1) _⦋1⦌ from p.wall) ∧
      ∀ i, (leg i ▷ (Δ[1] : SSet.{u+1})) ≫ H = panel (S:=mixed N 1) p.source i := by
  let P : J → (mixed N 1) _⦋2⦌ := p.source
  let a : (mixed N 1) _⦋0⦌ := triangle p.a p.h
  let w : (mixed N 1) _⦋1⦌ := p.wall
  have q (i : J) : (mixed N 1).δ 1 (P i) = M.app _ (generator i) :=
    (wide 1 _).trans ((p.s1 i).trans (m.2.2 i).symm)
  have e := attach a w P (fun i => (congrArg ((mixed N 1).δ 1) (q i)).trans
      ((vertices M i).2.trans m.1))
    (fun i => (wide 0 _).trans (p.s0 i))
  let H := paste _ _ e
  refine ⟨H,detect (fun b => ?_) (fun i => ?_),⟨at_left _ _ _ e 0,?_,fun i => ?_⟩,?_,paste_on _ _ e⟩
  · cases b
    · exact (at_left _ _ _ e 1).trans m.1.symm
    exact (at_right _ _ _ e 1).trans ((face 0 _).trans (p.w0.trans m.2.1.symm))
  · rw [at_generator H,show _ ≫ H = panel P i from paste_on _ _ e i]
    exact (panel_faces (fun _ => P i) false).2.1.trans (q i)
  · exact (at_right _ _ _ e 0).trans ((face 1 _).trans p.w1)
  · rw [at_generator H,show _ ≫ H = panel P i from paste_on _ _ e i]
    exact (panel_faces (fun _ => P i) false).1.trans ((wide 2 _).trans (p.s2 i))
  exact (SSet.yonedaEquiv (X:=mixed N 1) (n:=⦋1⦌)).apply_symm_apply w

end Steps

end GLCFoundations.BranchRect
