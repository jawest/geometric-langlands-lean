import GLCSumProduct
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sums
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
variable {J : Type u} (F : J → Ch k)

namespace Port

def restrict (f : X ⟶ Y) (p : Port a Y) : Port a X where
  run i := p.run i ≫ pre f _
  law := by
    intro i j t b c
    change (pre f _).app t ((p.run j).app t (Right.join b c)) = _
    rw [p.law,pre_comp]
    rfl

def combine (p : ∀ j, Port a (F j)) : Port a (total F) where
  run i := merge F _ (fun j => (p j).run i)
  law := by
    intro i j t b c
    apply detect F _ (t := t)
    intro l
    dsimp only
    rw [merge_pre,pre_comp,merge_pre,(p l).law]

theorem combine_restrict (p : ∀ j, Port a (F j)) (l : J) :
    restrict (inj F l) (combine F p) = p l := by
  apply Port.ext
  funext i
  apply NatTrans.ext
  funext t b
  exact merge_pre F (atPt a i) (fun j => (p j).run i) b l

theorem joint (p q : Port a (total F))
    (h : ∀ j, restrict (inj F j) p = restrict (inj F j) q) : p = q := by
  apply Port.ext
  funext i
  apply NatTrans.ext
  funext t b
  exact detect F _ _ _ (fun j => congrArg (fun v : Port a (F j) => (v.run i).app t b) (h j))

end Port
namespace Cell

def via (f : X ⟶ Y) (x : Cell a Y) : Cell a X :=
  (Port.restrict f x.read).build

theorem via_read (f : X ⟶ Y) (x : Cell a Y) (i : V.{u} n) (p : (link i).obj t) :
    ((via f x).read.run i).app t p = (pre f _).app t ((x.read.run i).app t p) := by
  rw [via,Port.build_read]
  rfl

theorem unique (x y : Cell a (total F))
    (h : ∀ j, via (inj F j) x = via (inj F j) y) : x = y := by
  apply injective
  apply Port.joint F
  intro j
  have e := congrArg read (h j)
  rw [via,via,Port.build_read,Port.build_read] at e
  exact e

def together (p : ∀ j, Cell a (F j)) : Cell a (total F) :=
  (Port.combine F (fun j => (p j).read)).build

theorem together_via (p : ∀ j, Cell a (F j)) (j : J) :
    via (inj F j) (together F p) = p j := by
  apply injective
  rw [via,together,Port.build_read,Port.build_read,Port.combine_restrict]

end Cell

end GLCFoundations.FieldStages.Weights.Sums
