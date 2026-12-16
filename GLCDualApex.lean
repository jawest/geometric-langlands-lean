import GLCDualGlue

/-! # Assembly over the specified pullback of the two limit comparison maps

The bridge point records both coherent triangles. Its image in the cone
space is terminal, with exactly the chosen pullback apex as source.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cones
open Right (arr)
open Span (reverse turn turn_comp turn_turn turn_id)
open Span.Under (RightInitial)
open Reflection (reverse_face reverse_quasi unreverse)
variable {m n p q : ℕ} {X Y K L S : SSet.{u}}

open Cocones.Assembly (Comparisons)
variable {P R : SSet.{u}} {f : R ⟶ K} {g : R ⟶ L} {i : K ⟶ P} {j : L ⟶ P}
  (h : IsPushout f g i j) (d : P ⟶ S)
  (x : (over (i ≫ d)) _⦋0⦌) (y : (over (j ≫ d)) _⦋0⦌)
  (b : (over (f ≫ i ≫ d)) _⦋0⦌)

variable {h d x y b} (c : Edges h d x y b)

abbrev legL : S _⦋1⦌ := (source _).app _ (left c)
abbrev legR : S _⦋1⦌ := (source _).app _ (right c)

theorem meet : S.δ 0 (legL c) = S.δ 0 (legR c) := by
  have t := c.same_source
  rw [reverse_face,reverse_face] at t
  exact t

theorem reflected_tip {Q : Square.Diagram S} {l r : S _⦋1⦌} (a : Square.Ends Q l r) :
    (Span.Under.target (S := reverse S) l r).app _ (Square.cocone ((flip_starts Q l r).mpr a)) =
      (Reflection.source l r).app _ (Square.cone a) := by
  rw [← flip_vertex a]
  rfl

theorem assemble [SSet.Quasicategory S] [Mono g]
    (hx : IsLimitVertex _ x) (hy : IsLimitVertex _ y) (hb : IsLimitVertex _ b)
    (Q : Square.Diagram S) (a : Square.Ends Q (legL c) (legR c))
    (q : Square.IsPullback Q) :
    ∃ w : c.frame.bridge _⦋0⦌,
      c.frame.toSpan.app _ w = Square.cone a ∧
      (source d).app _ (fromCocone (c.frame.toGlued.app _ w)) =
        (Reflection.source _ _).app _ (Square.cone a) ∧
      IsLimitVertex d (fromCocone (c.frame.toGlued.app _ w)) := by
  letI := reverse_quasi S
  letI := rev_mono (g := g)
  obtain ⟨w,e,t,r⟩ := c.assemble ((limit_iff _ _).mp hx) ((limit_iff _ _).mp hy)
    ((limit_iff _ _).mp hb) (flipSquare Q) ((flip_starts _ _ _).mpr a) ((flip_pushout Q).mpr q)
  have z := flip_vertex a
  refine ⟨w,e.trans z.symm,t.trans ?_,(limit_iff _ _).mpr ?_⟩
  · exact reflected_tip a
  rw [restore_rev]
  exact r

include h in
theorem glued_limit [SSet.Quasicategory S] [Mono g] (hp : HasPullbacks S)
    (hx : HasLimit (i ≫ d)) (hy : HasLimit (j ≫ d)) (hb : HasLimit (f ≫ i ≫ d)) :
    HasLimit d := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  obtain ⟨s,hs⟩ := hb
  obtain ⟨a⟩ := edges h d u v s hs
  obtain ⟨Q,e,pb⟩ := hp _ _ (meet a)
  obtain ⟨_,_,_,r⟩ := assemble a hu hv hs Q e pb
  exact ⟨_,r⟩

end GLCFoundations.CoherentNerve.Cones
