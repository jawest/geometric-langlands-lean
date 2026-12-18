import GLCUnionFlagTracks
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Resolution
variable {J : Type u} {k : Type u} [Field k] (F : J → Ch k) (A : Ch k)
variable {n m p q : ℕ} {t r : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} q}
open FiniteSupport (small put enter takeAt up)

variable {F A} {P Q X Y : SSet.{u}} {Z W : Kan.{u}}
open MonoidalClosed (curry uncurry comp)

open Bridge (atPt Cell onTail tail_pad bumped)
open CoherentNerve.Span (same_val)
variable {a : nerve.{u} _⦋n⦌} {v w : V.{u} n}
abbrev Times (X : SSet.{u}) (Z W : Kan.{u}) :
    maps X Z.val ⊗ sHom Z W ⟶ maps X W.val := comp X Z.val W.val

abbrev Corners (F : J → Ch k) (A : Ch k) (a : nerve.{u} _⦋n⦌) :=
  ∀ v : V.{u} n, link v ⟶ maps (bar F A) (atPt a v).val

def Law (b : Corners F A a) := ∀ {v w : V.{u} n} {t}
    (y : (link v).obj t) (x : (paths v w).obj t),
    (b w).app t (Right.join y (upPath x)) =
      (Times _ _ _).app t ((b v).app t y,(a.map _ _).app t x)

def rows (b : Grid (stages F A) a) : Corners F A a := fun v => collect (b.atVertex v)

theorem law (b : Grid (stages F A) a) : Law (rows b) := by
  intro v w t y c
  apply test
  intro r f z
  obtain ⟨p,d,i,x,u,rfl⟩ := onto z
  rw [nat,nat]
  change (Spaces.eval _ _).app r (_, (collect (b.atVertex w)).app r (Right.join
    ((link v).map f y) (upPath ((paths _ _).map f c)))) =
    (Spaces.eval _ _).app r (_, (comp (bar F A) (atPt a v).val (atPt a w).val).app r
      ((maps _ _).map f ((collect (b.atVertex v)).app t y),(sHom (atPt a v) (atPt a w)).map f ((a.map _ _).app t c)))
  rw [nat,nat,eval_comp,collect_at,collect_at,b.suffix]
  exact eval_comp _ _ _

def unfoldRows (b : Corners F A a) (h : Law b) : Grid (stages F A) a where
  atVertex j := (represent (Z := atPt a j)).symm (b j)
  suffix := by
    intro p d i v w t u y c
    let l (j) := (represent (Z := atPt a j)).symm (b j)
    have e (j) : collect (l j) = b j := represent.apply_symm_apply _
    apply test
    intro r f x
    rw [nat,nat]
    let z := (Right.leg i).map f u
    let s := (link v).map f y
    let q := (paths v w).map f c
    change (Spaces.eval _ _).app r (x, ((l w).run d i).app r (z,Right.join s (upPath q))) =
      (Spaces.eval _ _).app r (x, (comp (atD (stages F A) d i).val (atPt a v).val (atPt a w).val).app r
        ((sHom (atD (stages F A) d i) (atPt a v)).map f (((l v).run d i).app t (u,y)),(sHom (atPt a v) (atPt a w)).map f ((a.map _ _).app t c)))
    rw [nat,nat,eval_comp]
    erw [← collect_at (l w) d i x z (Right.join s (upPath q)),← collect_at (l v) d i x z s,e,e,h]
    exact eval_comp _ _ _

end Resolution
end GLCFoundations.Spaces.Subsets
