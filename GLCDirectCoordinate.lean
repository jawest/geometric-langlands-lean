import GLCDirectFunctor

/-! Use the previously constructed resolution with source zero. Its base is
terminal. For label a, adjoin a to every set in the stage string before
evaluating the original track on that coordinate. This makes the same
resolution available to every coordinate, including absent ones. -/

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

open scoped ZeroObject
open Sums (inj merge merge_pre)
open Spaces.Subsets.Resolution (bar Token Rel gen gen_surj tok_eq climb)
open Spaces (maps)
abbrev sums (F : J → Ch k) := FieldStages.diagram F
abbrev B (F : J → Ch k) := bar F (0 : Ch k)
abbrev M (F : J → Ch k) (Y : Ch k) := sHom (∐ F) Y

theorem prep_eq (f : X ⟶ Y) (Z : Ch k) : prep f Z = Sums.pre f Z :=
  ConeTrack.precomposition k Z f

theorem twice (f : X ⟶ Y) (g : Y ⟶ Z) (T : Ch k) :
    Sums.pre g T ≫ Sums.pre f T = Sums.pre (f ≫ g) T := by
  unfold Sums.pre
  rw [← Outgoing.restrict_comp]
  rfl

theorem leg_map (F : J → Ch k) (T : Ch k) {a b : Finset J} (e : a ⟶ b)
    (x : (sHom ((sums F).obj b) T).obj t) (j : a) :
    (Sums.pre (FieldStages.leg F a j) T).app t ((prep ((sums F).map e) T).app t x) =
      (Sums.pre (FieldStages.leg F b ⟨j.val,leOfHom e j.property⟩) T).app t x := by
  rw [prep_eq]
  have h := twice (FieldStages.leg F a j) ((sums F).map e) T
  unfold sums at h
  rw [FieldStages.transition] at h
  exact congrFun (NatTrans.congr_app h t) x

def adjoin (a : J) (s : Word J p) : Word J p where
  obj i := s.obj i ⊔ {a}
  map f := homOfLE (sup_le_sup (leOfHom (s.map f)) le_rfl)

def chooseAt (a : J) (s : Word J p) (l : V.{u} p) : (adjoin a s).obj l.down :=
  ⟨a,show a ∈ s.obj l.down ⊔ {a} from
    (show ({a} : Finset J) ≤ _ from le_sup_right) (Finset.mem_singleton_self _)⟩

def value (w : Tracks (sums F) Y P) (a : J) (z : Token F (0 : Ch k) t)
    (v : P.obj t) : (sHom (F a) Y).obj t :=
  (Sums.pre (FieldStages.leg F _ (chooseAt a z.d z.i)) Y).app t
    ((w.run (adjoin a z.d) z.i).app t (z.u,v))

theorem value_eq (w : Tracks (sums F) Y P) (a : J)
    {x y : Token F (0 : Ch k) t} (h : Rel x y) (v : P.obj t) :
    value w a x v = value w a y v := by
  cases h with
  | change d f i u x h =>
    exact congrArg ((Sums.pre (FieldStages.leg F _ (chooseAt a d (act f i))) Y).app t)
      (w.pull (adjoin a d) f u v)
  | pre d b u x h =>
    dsimp only [value]
    rw [w.prepend]
    exact leg_map F Y ((adjoin a d).map (homOfLE (show _ ≤ _ from
      SimplicialThickening.Path.le (J := V _) (b.obj 0)))) _ (chooseAt a d _)

end GLCFoundations.FieldStages.Weights.Direct
