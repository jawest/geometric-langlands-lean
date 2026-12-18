import GLCDirectPoint

/-! The first parameter of an outgoing simplex is the given cocone.
Each square varies in a stage flag, an apex flag and the interval bit
recording whether the initial apex occurs. The endpoints retain the
entire target track and postcomposition of the source track. -/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Direct
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
open Sums (link)
open CoherentNerve.Span (bump shift)
open Telescope (upPath)
open Spaces.Subsets (Word send before lo hi splice splitIso splice_pre splice_post splice_map splice_sides sides_splice sides)
variable {k : Type u} [Field k]

open Sums (atPt Cell Port onTail tail_pad bumped)
open CoherentNerve.Span (same_val direct clock stem_unique stem bit)
open EndpointPath (I)
open Telescope (start)
open Spaces.Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate frontPt zero drop single)
variable {J : Type u} {D : Finset J ⥤ Ch k} {F : J → Ch k}
variable {n m p q : ℕ} {t r : SimplexCategoryᵒᵖ}
variable {i j : V.{u} n} {l l' : V.{u} p} {s : Word J p}
variable {X Y Z : Ch k} {P Q : SSet.{u}}
variable {b d : Data D 0}

def Tracks.pre (w : Tracks D Y P) (f : Q ⟶ P) : Tracks D Y Q where
  run s l := Right.leg l ◁ f ≫ w.run s l
  pull := fun {_ _} s θ {_ _} u v => w.pull s θ u (f.app _ v)
  prepend := fun {_} s {_ _ _} a u v => w.prepend s a u (f.app _ v)

def Tracks.cast (w : Tracks D Y P) (e : Y = Z) : Tracks D Z P := e ▸ w

theorem Tracks.cast_run (w : Tracks D Y P) (e : Y = Z) (u : (Right.leg l).obj t) (v : P.obj t) :
    ((w.cast e).run s l).app t (u,v) = Right.move rfl e ((w.run s l).app t (u,v)) := by
  subst Z; rfl

abbrev Out (b d : Data D 0) := Cylinder.Mapped (X := under (diagram D)) b d

@[ext] structure Display (b d : Data D 0) (n : ℕ) where
  x : ∀ i : V.{u} n, link i ⟶ sHom (apex b) (apex d)
  sq : ∀ i : V.{u} n, Tracks D (apex d) (link i ⊗ I)
  low : ∀ i {p} (s : Word J p) {l : V.{u} p} {t} (u : (Right.leg l).obj t) (y : (link i).obj t),
    ((sq i).run s l).app t (u,y,clock t 0) = track d s l u
  high : ∀ i {p} (s : Word J p) {l : V.{u} p} {t} (u : (Right.leg l).obj t) (y : (link i).obj t),
    ((sq i).run s l).app t (u,y,clock t 1) = (sHomComp _ _ _).app t (track b s l u,(x i).app t y)
  join : ∀ {i j : V.{u} n} {t} (y : (link i).obj t) (c : (paths (bump i) (bump j)).obj t),
    (x j).app t (Right.join y c) = (x i).app t y
  trim : ∀ {i j : V.{u} n} {p} (s : Word J p) {l : V.{u} p} {t} (u : (Right.leg l).obj t)
    (y : (link i).obj t) (c : (paths (bump i) (bump j)).obj t) (a : I.obj t),
    ((sq j).run s l).app t (u,Right.join y c,a) = ((sq i).run s l).app t (u,y,a)

namespace Out
variable (z : (Out b d) _⦋n⦌)
abbrev raw : Data D (n+1) := z.val.val
theorem front : (raw z).pull (frontPt n) = b := z.val.property
theorem tail : (raw z).pull (drop n) = d.pull (zero n) := z.property
def cell : Cell (peak (apex d) n) (apex b) where
  val := (raw z).tip
  base := congrArg apex (front z)
  tail := by
    have e : d.tip = Right.point (apex d) := simplicialNerveVertices.injective rfl
    exact (congrArg ConeData.tip (tail z)).trans (congrArg ((ambient k).map (zero n).op) e)
end Out

end GLCFoundations.FieldStages.Weights.Direct
