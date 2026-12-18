import GLCDirectCollect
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
open Spaces.Subsets.Resolution (bar Token Rel gen_surj tok_eq climb)
open Spaces (maps)
open scoped Spaces
open MonoidalClosed (curry uncurry uncurry_eq uncurry_natural_left uncurry_curry uncurry_injective)
open Spaces.Subsets.Resolution (ev_curry nat)
open FiniteSupport (inc)

def forget (F : J → Ch k) (s : Word J p) (l : V.{u} p) : Right.leg l ⟶ B F where
  app _ u := token (seed F s l u)
  naturality _ _ f := funext fun u => (seed_map F s u f).symm

theorem inc_natural (F : J → Ch k) (Y : Ch k) {a b : Finset J} (e : a ⟶ b) :
    Sums.pre (inc F b) Y ≫ prep ((sums F).map e) Y = Sums.pre (inc F a) Y := by
  rw [prep_eq,twice]
  exact congrArg (fun g => Sums.pre g Y) ((FiniteSupport.coc F).w e)

theorem inc_leg (F : J → Ch k) (Y : Ch k) (a : Finset J) (j : a) (x : (M F Y).obj t) :
    (Sums.pre (FieldStages.leg F a j) Y).app t ((Sums.pre (inc F a) Y).app t x) =
    (Sums.pre (inj F j.val) Y).app t x := by
  have h := twice (FieldStages.leg F a j) (inc F a) Y
  rw [show FieldStages.leg F a j ≫ inc F a = inj F j.val from
    FieldStages.include_leg (FiniteSupport.sumFan F) a j] at h
  exact congrFun (NatTrans.congr_app h t) x

def decode (g : P ⟶ maps (B F) (M F Y)) : Tracks (sums F) Y P where
  run s l := forget F s l ▷ P ≫ MonoidalClosed.uncurry g ≫ Sums.pre (inc F (s.obj l.down)) Y
  pull := by
    intro p q s f l t u v
    have h : token (seed F (res s f) l u) = token (seed F s (act f l) (send f u)) :=
      Quot.sound (Rel.change s f l u _ (same _ _))
    exact congrArg (fun w => (Sums.pre (inc F (s.obj (act f l).down)) Y).app t
      ((MonoidalClosed.uncurry g).app t (w,v))) h
  prepend := by
    intro p s l l' t c u v
    have h : token (seed F s l' (Right.join (before c) u)) = token (seed F s l u) :=
      Quot.sound (Rel.pre s c u _ (same _ _))
    exact (congrArg (fun w => (Sums.pre (inc F (s.obj l'.down)) Y).app t
      ((MonoidalClosed.uncurry g).app t (w,v))) h).trans
      (congrFun (NatTrans.congr_app (inc_natural F Y (homOfLE (climb s c))) t)
        ((MonoidalClosed.uncurry g).app t (token (seed F s l u),v))).symm

theorem decode_at (g : P ⟶ maps (B F) (M F Y)) (s : Word J p) (u : (Right.leg l).obj t)
    (v : P.obj t) :
    ((decode g).run s l).app t (u,v) =
      (Sums.pre (inc F (s.obj l.down)) Y).app t
        ((Spaces.eval _ (M F Y)).app t (token (seed F s l u),g.app t v)) := by
  dsimp only [decode]
  rw [uncurry_eq]
  rfl

end GLCFoundations.FieldStages.Weights.Direct
