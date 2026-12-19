import GLCPairRectCofork
import GLCPairRectVertical
import GLCPairRectImage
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

open LinearPost.Signed (track track_injective trace moving coefficient)
open FiberCone.Cospan (line)
open Square.Rational (C)
namespace Sample

abbrev result (a : Bool → ℚ) (b : Bool) :=
  (newDiagram (mapped a)).app (op ⦋1⦌) (generator b)

theorem branch_eq (a : Bool → ℚ) (b : Bool) :
    result a b = edge (first (raw b (a b))) := by
  unfold result
  rw [strict_edge,cell_eq]

theorem same_base (a a' : Bool → ℚ) :
    strictPair Control.f (𝟙 A) =
      (mapped a).cells ≫ diagram (LinearPost.nerve ℚ) 0 ∧
    (mapped a).cells ≫ diagram (LinearPost.nerve ℚ) 0 =
      (mapped a').cells ≫ diagram (LinearPost.nerve ℚ) 0 := by
  have e (v : Bool → ℚ) : strictPair Control.f (𝟙 A) =
      (mapped v).cells ≫ diagram (LinearPost.nerve ℚ) 0 := by
    refine Eq.trans ?_ (mapped v).base.symm
    apply detect
    intro b
    rw [strictPair_edge,← base_edge (mapped v),cell_eq,raw_first]
    rfl
  exact ⟨e a,(e a).symm.trans (e a')⟩

theorem different (a : Bool → ℚ) : result a false ≠ result a true := by
  apply separate
  rw [cell_eq,cell_eq]
  intro e
  have h := congrArg ((LinearPost.nerve ℚ).δ (2 : Fin 3)) e
  rw [raw_first,raw_first] at h
  exact nontrivial (edge_injective h)

theorem sensitive (b : Bool) (a a' : Bool → ℚ) :
    result a b = result a' b ↔ a b = a' b := by
  rw [branch_eq,branch_eq]
  refine ⟨fun e => ?_,fun h => by rw [h]⟩
  have w : (LinearPost.nerve ℚ).δ 0 (raw b (a b)) =
      (LinearPost.nerve ℚ).δ 0 (raw b (a' b)) := by
    refine (congrFun ((toModules line).naturality (SimplexCategory.δ (0 : Fin 3)).op)
      (input b (a b))).symm.trans ?_
    refine Eq.trans ?_ (congrFun ((toModules line).naturality (SimplexCategory.δ (0 : Fin 3)).op)
      (input b (a' b)))
    exact congrArg ((toModules line).app (op ⦋1⦌))
      ((input_faces _ _).2.1.trans (input_faces _ _).2.1.symm)
  have q {x y : (LinearPost.nerve ℚ) _⦋2⦌} (h : x = y) :
      HEq (trianglePath x) (trianglePath y) := by subst y; rfl
  apply track_injective
  rw [← raw_track b,← raw_track b (a' b)]
  exact eq_of_heq (q (faithful w e))

def signs (b : Bool) : ℚ := if b then -1 else 1

/-- Reversing the right track alone changes exactly the right strict
arrow. Both input tracks are nondegenerate and both are recovered. -/
theorem regression :
    result signs false ≠ result signs true ∧
    result signs false = result (fun _ => 1) false ∧
    result signs true ≠ result (fun _ => 1) true ∧
    ∀ b, let T := raw b (signs b)
         pre (first T) (walk (short12 T)) = track (signs b) ∧
         coefficient (signs b) = signs b ∧
         ¬ ∃ x, (hom (M line line) (M line C)).σ 0 x = track (signs b) := by
  refine ⟨different signs,(sensitive _ _ _).mpr rfl,
    fun e => (show (-1 : ℚ) ≠ 1 by decide) ((sensitive _ _ _).mp e),fun b => ?_⟩
  exact ⟨(edges _).2.2.trans (raw_track b _),trace _,moving (by cases b <;> decide)⟩

end Sample

end GLCFoundations.PairRect
