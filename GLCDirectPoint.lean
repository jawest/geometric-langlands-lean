import GLCDirectAssembly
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

theorem peak_unit (X : Ch k) (c : (paths (bump i) (bump j)).obj t) :
    (onTail (peak X n) i j).app t c = unit X t := by
  obtain ⟨c,rfl⟩ := Sums.tail_surj c
  exact same_val (x := i) (y := j) (tail_pad (a := peak X n))
    (bumped (peak X n) i) (bumped (peak X n) j) rfl rfl c

theorem right_id (x : (sHom X Y).obj t) : (sHomComp _ _ _).app t (x,unit Y t) = x :=
  congrFun (NatTrans.congr_app (e_comp_id SSet X Y) t) x

abbrev row (c : Data D n) (i : V.{u} n) := (view c).atVertex i
abbrev apex (b : Data D 0) := atPt b.tip (first 0)
abbrev track (b : Data D 0) (s : Word J p) (l : V.{u} p) (u : (Right.leg l).obj t) :=
  ((row b (first 0)).run s l).app t (u,direct t)

theorem row_pull (c : Data D n) (θ : ⦋m⦌ ⟶ ⦋n⦌) (v : V.{u} m)
    (u : (Right.leg l).obj t) (y : (link v).obj t) :
    ((row (c.pull θ) v).run s l).app t (u,y) =
      ((row c (act θ v)).run s l).app t (u,Cell.pushed θ y) := by
  have h := read_natural c s (𝟙 ⦋p⦌) θ u y
  rw [send_id] at h
  exact h

theorem row_eq {c e : Data D n} (a : c = e) {y : (link i).obj t}
    (h : atPt c.tip i = atPt e.tip i) (u : (Right.leg l).obj t) :
    Right.move rfl h (((row c i).run s l).app t (u,y)) = ((row e i).run s l).app t (u,y) := by
  subst e; rfl

theorem data_ext {c e : Data D n} (a : c.tip = e.tip)
    (h : ∀ (i : V.{u} n) {p} (s : Word J p) (l : V.{u} p) {t} (u : (Right.leg l).obj t)
      (y : (link i).obj t), Right.move rfl (congrArg (fun x => atPt x i) a)
      (((row c i).run s l).app t (u,y)) = ((row e i).run s l).app t (u,y)) : c = e := by
  apply encode.injective
  have aux {x y : (ambient k) _⦋n⦌} (v : Grid D x) (w : Grid D y)
      (a : x = y) (h : ∀ (i : V.{u} n) {p} (s : Word J p) (l : V.{u} p) {t} (u : (Right.leg l).obj t)
      (z : (link i).obj t), Right.move rfl (congrArg (fun x => atPt x i) a)
        (((v.atVertex i).run s l).app t (u,z)) = ((w.atVertex i).run s l).app t (u,z)) :
      (Sigma.mk x v : Σ x : (ambient k) _⦋n⦌, Grid D x) = Sigma.mk y w := by
    subst y
    apply congrArg (Sigma.mk x)
    apply Grid.ext
    funext i
    apply Tracks.ext
    funext p s l
    apply NatTrans.ext
    funext t z
    exact h i s l z.1 z.2
  exact aux _ _ a h

end GLCFoundations.FieldStages.Weights.Direct
