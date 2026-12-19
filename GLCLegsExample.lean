import GLCLegsTerminal
import GLCLegsProjector
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Legs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (clock)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Matching (shrink)
open Assembly (Covers)
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open EndpointPath (I hold)
variable {X Y Z S K P : SSet.{u+1}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {B : Ch k}
attribute [local instance] Spaces.quasicategory

theorem prescription (p : B ⟶ B) (h : p ≫ p = p) (f : ambient k ⟶ S) :
    ∃ v : (Out (seen origin (cone (edge p) f)) (seen origin (cone (edge p) f))) _⦋0⦌,
      v.val.tip = f.app _ (edge p) := by
  have e : (seen origin (cone (edge p) f)).tip = f.app _ (CoherentNerve.vertex B) :=
    (arrow_tip (edge p) f).trans (congrArg (f.app _) (qedge p).tgt_eq)
  have n (i : Fin 2) := (congrFun (f.naturality (SimplexCategory.δ i).op) (edge p)).symm
  have m (i : Fin 3) := (congrFun (f.naturality (SimplexCategory.δ i).op) (triangle p p)).symm
  obtain ⟨u,v,w⟩ := triangle_faces p p
  rw [h] at w
  exact old _ (first_leg (edge p) f)
    ((n 1).trans ((congrArg (f.app _) (qedge p).src_eq).trans e.symm))
    ((n 0).trans ((congrArg (f.app _) (qedge p).tgt_eq).trans e.symm))
    (f.app _ (triangle p p))
    ((m 2).trans (congrArg (f.app _) u)) ((m 0).trans (congrArg (f.app _) v))
    ((m 1).trans (congrArg (f.app _) w))

/-- A chain idempotent nontrivial up to homotopy obstructs a free
extension even in a mapped diagram with a universal cocone. -/
theorem obstruction (p : B ⟶ B) (h : p ≫ p = p) (ne : ¬Nonempty (Homotopy (𝟙 B) p)) :
    let b := cone (edge p) (Spaces.toSpaces B)
    ∃ v : (Out (seen origin b) (seen origin b)) _⦋0⦌,
      v.val.tip = (Spaces.toSpaces B).app _ (edge p) ∧
      (∀ w : Chart (rim b) (tips b v), last ∉ w.dom.obj _) ∧ ¬Pass (chart b v) stable := by

  intro b
  obtain ⟨v,e⟩ := prescription p h (Spaces.toSpaces B)
  refine ⟨v,e,blocked v ?_⟩
  intro T a r s
  have j : b.cells.app _ last = (Spaces.toSpaces B).app _ (edge (𝟙 B)) := by
    refine (last_leg (edge p) (Spaces.toSpaces B)).trans ?_
    apply congrArg ((Spaces.toSpaces B).app (op ⦋1⦌))
    exact (congrArg ((ambient k).σ 0) (qedge p).tgt_eq).trans
      (ConeRotation.identity_edge B).symm
  exact ne (terminal_test B p T (a.trans j) (r.trans e) (s.trans j))

end GLCFoundations.FilteredField.Legs
