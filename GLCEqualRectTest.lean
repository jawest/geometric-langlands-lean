import GLCEqualRectColumns
import GLCEqualRectSample
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.EqualRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

open PairRect (K atTime)
open PairRect.Sample (signs)
open LinearPost.Signed (trace moving coefficient track)
namespace Signed
local notation "N" => LinearPost.nerve ℚ

theorem detected {T : Bool → N _⦋3⦌} {r : Bool → Bool} (e : T = input r)
    (p : Steps T) : p.j false ≠ p.j true := by
  subst T
  exact distinct _ p

/-- Both the zero/identity control and the equal-map control admit
actual strict cofork replacements with distinct parallel arrows. -/
theorem regression (r : Bool → Bool) :
    ∃ (d : K ⟶ N) (c : ConeData d 1) (p : Steps (read c.cells))
      (F : K ⟶ mixed N 2) (H : K ⊗ Δ[1] ⟶ mixed N 1),
      read c.cells = input r ∧ p.j false ≠ p.j true ∧
      p.j false ≫ p.cofork.π = p.j true ≫ p.cofork.π ∧
      F ≫ reindex N (SimplexCategory.δ (0 : Fin 3)) = c.cells ∧
      atTime _ 1 ≫ H = F ≫ reindex N (SimplexCategory.δ (1 : Fin 3)) ∧
      read (atTime _ 0 ≫ H) = p.bottom ∧
      H ≫ apex N 1 = Cocones.fixed _ (edge p.h) ∧
      (N).δ 0 c.tip = vertex p.D := by
  obtain ⟨R,e⟩ := realize _ (compatible r)
  let c := complete R
  obtain ⟨p,F,H,a,b,v,_,h,t,_,_⟩ := rectify c
  exact ⟨_,c,p,F,H,e,detected e p,p.cofork.condition,a,b,v,h,t⟩

theorem signs_detected :
    lifted (signs false) ≠ lifted (signs true) ∧
    ∀ b, coefficient (signs b) = signs b ∧
      ¬ ∃ x, (hom PairRect.Sample.A B).σ 0 x = track (signs b) :=
  ⟨fun e => (show (1 : ℚ) ≠ -1 by decide) (distinguish e),fun b =>
    ⟨trace _,moving (by cases b <;> decide)⟩⟩

end Signed

end GLCFoundations.EqualRect
