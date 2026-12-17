import GLCFlagPorts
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

open FieldStages (leg)
open PerfectNerve (Good)
variable {k : Type u} [Field k] (F : J → Ch k) (A : Ch k)

theorem port_law (W : Grid (stages F A) a)
    (g : ∀ j : V.{u} n, link j ⟶ sHom (union F A) (Bridge.atPt a j))
    (h : ∀ j, restrictMaps (into F A) (g j) = W.atVertex j) (j j' : V.{u} n) :
    Bridge.concat j j' ≫ g j' =
      (g j ▷ paths (bump j) (bump j')) ≫ (sHom (union F A) (Bridge.atPt a j) ◁ Bridge.onTail a j j') ≫ sHomComp _ _ _ := by
  apply detect
  intro s
  apply NatTrans.ext
  funext t b
  obtain ⟨v,x⟩ := b
  obtain ⟨x,rfl⟩ := Sums.tail_surj x
  change (Bridge.pre ((into F A).ι.app s) _).app t ((g j').app t (Right.join v (upPath x))) =
    (Bridge.pre ((into F A).ι.app s) _).app t
      ((sHomComp _ _ _).app t ((g j).app t v,(Bridge.onTail a j j').app t (upPath x)))
  rw [onTail,← Bridge.pre_post]
  have e := W.suffix (ComposableArrows.mk₀ s) (i := first 0) (seed t) v x
  rw [← h j',← h j] at e
  exact e

theorem lift (W : Grid (stages F A) a) (h : Flat W) :
    ∃! x : Bridge.Port a (union F A), via (into F A) x = W := by
  choose g e using fun j => (glue F A _ (h j)).exists
  let x : Bridge.Port a (union F A) := {
    run := g
    law := by
      intro i j t b c
      exact congrFun (NatTrans.congr_app (port_law F A W g e i j) t) (b,c) }
  have l : via (into F A) x = W := Grid.ext (funext e)
  exact ⟨x,l,fun _ m => via_inj F A (m.trans l.symm)⟩

theorem flat_iff (W : Grid (stages F A) a) :
    Flat W ↔ ∃ x : Bridge.Port a (union F A), via (into F A) x = W := by
  refine ⟨fun h => (lift F A W h).exists,?_⟩
  rintro ⟨x,rfl⟩
  exact flat_via _ _

end GLCFoundations.Spaces.Subsets
