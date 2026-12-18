import GLCDirectClamp

/-! The encoded tracks split off from the space of maps on the resolution.
Only decode after collect needs to be the identity. The cylinder extension
for the resolution over the terminal space gives the constant-map comparison. -/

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

theorem decode_collect (w : Tracks (sums F) Y P) : decode (collect w) = w := by
  apply Tracks.ext
  funext p s l
  apply NatTrans.ext
  funext t z
  obtain ⟨u,v⟩ := z
  rw [decode_at]
  apply Sums.detect (FieldStages.family F (s.obj l.down)) Y
  intro j
  exact (inc_leg F Y _ j _).trans
    ((collect_at w (seed F s l u) v j.val).trans (value_existing w s u v j.val j.property))

theorem decode_pre (g : P ⟶ maps (B F) (M F Y)) (f : Q ⟶ P) :
    decode (f ≫ g) = (decode g).pre f := by
  apply Tracks.ext
  funext p s l
  apply NatTrans.ext
  funext t z
  obtain ⟨u,v⟩ := z
  rw [decode_at]
  exact (decode_at g s u (f.app t v)).symm

def constant (X Y : SSet.{u}) : Y ⟶ maps X Y := MonoidalClosed.curry (ChosenFiniteProducts.snd X Y)

theorem eval_constant {X Y : SSet.{u}} (x : X.obj t) (y : Y.obj t) :
    (Spaces.eval _ Y).app t (x,(constant X Y).app t y) = y :=
  ev_curry _ x y

theorem small_iso (F : J → Ch k) (Y : SSet.{u}) :
    Spaces.Straight.EquivMap (constant (FiniteSupport.small F (0 : Ch k)) Y) := by
  let X := FiniteSupport.small F (0 : Ch k)
  let back : maps X Y ⟶ Y :=
    (show maps X Y ⟶ X ⊗ maps X Y from
      {app := fun t y => (empty F t,y)
       naturality := fun _ _ _ => funext fun _ => Prod.ext (same _ _) rfl}) ≫ Spaces.eval X Y
  have a : constant X Y ≫ back = 𝟙 _ := by
    ext t y : 2
    exact eval_constant (empty F t) y
  have b : back ≫ constant X Y = 𝟙 _ := by
    apply uncurry_injective
    rw [uncurry_natural_left,constant,uncurry_curry,uncurry_eq]
    ext t ⟨x,y⟩ : 2
    exact congrArg (fun w => (Spaces.eval X Y).app t (w,y)) (same (empty F t) x)
  refine ⟨back,?_,?_⟩
  · rw [a]; exact ⟨ChosenFiniteProducts.fst _ _,rfl,rfl⟩
  rw [b]; exact ⟨ChosenFiniteProducts.fst _ _,rfl,rfl⟩

theorem const_equiv (F : J → Ch k) (Y : SSet.{u}) [SSet.KanComplex Y] :
    Spaces.Straight.EquivMap (constant (B F) Y) := by
  letI := Spaces.internal_kan (B F) Y
  have e : constant (B F) Y = constant (FiniteSupport.small F (0 : Ch k)) Y ≫
      Spaces.Subsets.Resolution.index F (0 : Ch k) Y := by
    apply uncurry_injective
    rw [Spaces.Subsets.Resolution.index,Spaces.restrict,MonoidalClosed.uncurry_pre_app,
      constant,constant,uncurry_curry,uncurry_curry]
    rfl
  rw [e]
  exact (small_iso F Y).comp (Spaces.Subsets.Resolution.equiv F 0 Y)

end GLCFoundations.FieldStages.Weights.Direct
