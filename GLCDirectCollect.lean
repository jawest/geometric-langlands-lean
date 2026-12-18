import GLCDirectCoordinate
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

abbrev token {A : Ch k} (z : Token F A t) := Spaces.Subsets.Resolution.gen z

def coordinate (w : Tracks (sums F) Y P) (a : J) : B F ⊗ P ⟶ sHom (F a) Y where
  app _ z := Quot.lift (fun x => value w a x z.2) (fun _ _ h => value_eq w a h z.2) z.1
  naturality := by
    intro t r f
    funext ⟨x,v⟩
    obtain ⟨z,rfl⟩ := gen_surj x
    exact congrFun (((w.run (adjoin a z.d) z.i) ≫
      Sums.pre (FieldStages.leg F _ (chooseAt a z.d z.i)) Y).naturality f) (z.u,v)

def collect (w : Tracks (sums F) Y P) : P ⟶ maps (B F) (M F Y) :=
  curry (merge F Y (coordinate w))

theorem collect_at (w : Tracks (sums F) Y P) (z : Token F (0 : Ch k) t)
    (v : P.obj t) (a : J) :
    (Sums.pre (inj F a) Y).app t
      ((Spaces.eval _ (M F Y)).app t (Spaces.Subsets.Resolution.gen z,(collect w).app t v)) = value w a z v := by
  rw [collect,ev_curry]
  exact merge_pre F Y (coordinate w) (Spaces.Subsets.Resolution.gen z,v) a

theorem collect_pre (w : Tracks (sums F) Y P) (g : Q ⟶ P) :
    collect (w.pre g) = g ≫ collect w := by
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_eq,uncurry_eq]
  ext t ⟨x,v⟩ : 2
  obtain ⟨z,rfl⟩ := gen_surj x
  apply Sums.detect F Y
  intro a
  exact (collect_at (w.pre g) z v a).trans (collect_at w z (g.app t v) a).symm

theorem same (x y : (FiniteSupport.small F (0 : Ch k)).obj t) : x = y := by
  apply Subtype.ext
  exact (StableSquare.from_zero k (∐ F) (isZero_zero _) t x.val).trans
    (StableSquare.from_zero k (∐ F) (isZero_zero _) t y.val).symm

def empty (F : J → Ch k) (t : SimplexCategoryᵒᵖ) : (FiniteSupport.small F (0 : Ch k)).obj t :=
  (FiniteSupport.enter F (0 : Ch k) ∅).app t
    (0 : (mappingModule k 0 ((sums F).obj ∅)).obj t)

def seed (F : J → Ch k) (s : Word J p) (l : V.{u} p) (u : (Right.leg l).obj t) :
    Token F (0 : Ch k) t := ⟨p,s,l,u,empty F t,same _ _⟩

theorem seed_map (F : J → Ch k) (s : Word J p) (u : (Right.leg l).obj t) (f : t ⟶ r) :
    (B F).map f (Spaces.Subsets.Resolution.gen (seed F s l u)) = Spaces.Subsets.Resolution.gen (seed F s l ((Right.leg l).map f u)) :=
  congrArg Spaces.Subsets.Resolution.gen (tok_eq rfl rfl (same _ _))

end GLCFoundations.FieldStages.Weights.Direct
