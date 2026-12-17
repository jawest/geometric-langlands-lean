import GLCFlagImage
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
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} n}

variable {J : Type u} {D : Finset J ⥤ Kan.{u}} {X Y Z : Kan.{u}}
variable {a : nerve.{u} _⦋n⦌} {b : nerve.{u} _⦋m⦌}
variable {P Q : SSet.{u}} {d : ComposableArrows (Finset J) p}

abbrev seed (t : SimplexCategoryᵒᵖ) : (Right.leg (first.{u} 0)).obj t := Span.direct t

def focus (i : V.{u} p) := SimplexCategory.const ⦋0⦌ ⦋p⦌ i.down

abbrev startAt (i : V.{u} p) (t : SimplexCategoryᵒᵖ) : (Right.leg i).obj t :=
  send (focus i) (seed t)

namespace Tracks

variable (W : Tracks D Y P)

/-- Strictness means independence of every stage flag, including
nonconstant flags in positive dimensions. -/
def Flat : Prop := ∀ {p} (d : Word J p) {i : V.{u} p} {t}
    (u u' : (Right.leg i).obj t) (v : P.obj t),
    (W.run d i).app t (u,v) = (W.run d i).app t (u',v)

def sample (s : Finset J) : P ⟶ sHom (D.obj s) Y where
  app t v := (W.run (ComposableArrows.mk₀ s) (first 0)).app t (seed t,v)
  naturality := by
    intro t r θ
    funext v
    exact congrFun ((W.run (ComposableArrows.mk₀ s) (first 0)).naturality θ) (seed t,v)

theorem at_start (d : Word J p) (i : V.{u} p) (v : P.obj t) :
    (W.run d i).app t (startAt i t,v) = (W.sample (d.obj i.down)).app t v := by
  have e := W.pull d (focus i) (seed t) v
  have l (x : Word J 0) : (W.run x (first 0)).app t (seed t,v) =
      (W.sample (x.obj (first.{u} 0).down)).app t v := by
    obtain ⟨s,rfl⟩ : ∃ s, x = ComposableArrows.mk₀ s := ⟨_,ComposableArrows.ext₀ rfl⟩
    rfl
  exact e.symm.trans (l _)

theorem constant_value (h : W.Flat) (d : Word J p)
    (u : (Right.leg i).obj t) (v : P.obj t) :
    (W.run d i).app t (u,v) = (W.sample (d.obj i.down)).app t v :=
  (h d u (startAt i t) v).trans (W.at_start d i v)

theorem compatible (h : W.Flat) {r s : Finset J} (f : r ⟶ s) :
    W.sample s ≫ Bridge.pre (D.map f) Y = W.sample r := by
  apply NatTrans.ext
  funext t v
  let d := ComposableArrows.mk₁ f
  have e := W.prepend d (i' := first 1) (i := last 1) (Span.direct t) (startAt (last 1) t) v
  rw [constant_value W h,constant_value W h] at e
  exact e.symm

end Tracks

end GLCFoundations.Spaces.Subsets
