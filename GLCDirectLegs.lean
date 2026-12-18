import GLCDirectRetract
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

variable {z : Data (sums F) 0}
open PathExtension (endpoint)
open CoherentNerve.Span.Under (pathFiber pathMap pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_pre run_eval)
open Spaces.Bridge (Chart)

/-- The original augmented finite-sum diagram with its specified chain inclusions. -/
abbrev root (F : J → Ch k) : Data (sums F) 0 := FiniteSupport.cone F

theorem track_root (F : J → Ch k) (s : Word J p) (u : (Right.leg l).obj t) :
    track (root F) s l u = (eHomEquiv SSet (inc F (s.obj l.down))).app t PUnit.unit := by
  let r := Spaces.Subsets.seed.{u} t
  let f := Spaces.Subsets.focus l
  have e := (row (root F) (first 0)).pull s f r (direct t)
  have b : track (root F) s l u = track (root F) (res s f) (first 0) r := e.symm
  have m (x : Word J 0) : track (root F) x (first 0) r =
      (eHomEquiv SSet (inc F (x.obj 0))).app t PUnit.unit := by
    obtain ⟨i,rfl⟩ : ∃ i, x = ComposableArrows.mk₀ i := ⟨_,ComposableArrows.ext₀ rfl⟩
    have h : raw (root F) (ComposableArrows.mk₀ i) = edge (inc F i) := FiniteSupport.leg_edge F i
    exact Span.same_val (x := L 0 (first 0)) (y := R 0 (first 0)) h
      (src (root F) _ _) (dst (root F) _ _) rfl rfl (splice r (direct t))
  exact b.trans (m _)

theorem post_root (F : J → Ch k) (s : Word J p) (u : (Right.leg l).obj t)
    (x : (M F Y).obj t) :
    (sHomComp _ _ _).app t (track (root F) s l u,x) = (Sums.pre (inc F (s.obj l.down)) Y).app t x := by
  rw [track_root,← prep_eq];rfl

def baseTrack (z : Data (sums F) 0) (P : SSet.{u}) : Tracks (sums F) (apex z) P :=
  (row z (first 0)).pre {app := fun t _ => direct t, naturality := fun _ _ _ => rfl}

def highTrack (g : P ⟶ M F Y) : Tracks (sums F) Y P :=
  decode (g ≫ constant (B F) (M F Y))

theorem high_at (g : P ⟶ M F Y) (s : Word J p) (u : (Right.leg l).obj t) (v : P.obj t) :
    ((highTrack g).run s l).app t (u,v) =
      (Sums.pre (inc F (s.obj l.down)) Y).app t (g.app t v) := by
  rw [highTrack,decode_at,NatTrans.comp_app,types_comp_apply,eval_constant]

end GLCFoundations.FieldStages.Weights.Direct
