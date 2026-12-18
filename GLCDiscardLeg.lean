import GLCDiscardPreserve
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Discard
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
open Spaces.Subsets (splice_sides sides)
variable {k : Type u} [Field k]
open Direct
open scoped ZeroObject
open CategoryTheory.Category
variable {J : Type u}

variable (B : Ch k) (F : J → Ch k)

theorem edge_detect {X Y : Ch k} (a : (ambient k) _⦋1⦌) (f : X ⟶ Y)
    (l : a.obj (pt (L 0 (first 0))) = X) (r : a.obj (pt (R 0 (first 0))) = Y)
    (h : ∀ t (x : (paths (L 0 (first 0)) (R 0 (first 0))).obj t),
      Right.move l r ((a.map _ _).app t x) = constAt f t) :
    a = edge f := by
  subst X Y
  refine (edge_arrow a).symm.trans ?_
  apply congrArg edge
  apply (eHomEquiv SSet).injective
  rw [CoherentNerve.arrow,Equiv.apply_symm_apply]
  apply NatTrans.ext
  funext t x
  exact h t _

theorem legs (s : Finset J) :
    (cocone B F).cells.app _ (FiniteSupport.vertex s) = edge (inclusion B F s) := by
  let d := ComposableArrows.mk₀ s
  let c := cocone B F
  refine edge_detect (Direct.raw c d) (inclusion B F s) (Direct.src c d (first 0))
    (Direct.dst c d (first 0)) ?_
  intro t x
  have e : (sides x).2 = Span.direct t := by
    apply flags_ext
    intro i
    ext z
    obtain ⟨z⟩ := z
    fin_cases z
    · exact iff_of_true (((sides x).2.obj i).left) ((Span.direct t).obj i).left
    exact iff_of_true (((sides x).2.obj i).right) ((Span.direct t).obj i).right
  rw [← splice_sides x,e]
  exact tracks B F d (first 0) (sides x).1

theorem mapped_legs (A : Ch k) (s : Finset J) :
    (Spaces.applyCone (Spaces.toSpaces A) (cocone B F)).cells.app _ (FiniteSupport.vertex s) =
      edge (Spaces.post A (inclusion B F s)) := by
  change (Spaces.toSpaces A).app _ ((cocone B F).cells.app _ (FiniteSupport.vertex s)) = _
  rw [legs]
  exact Spaces.edge_post A _

end GLCFoundations.FieldStages.Weights.Discard
