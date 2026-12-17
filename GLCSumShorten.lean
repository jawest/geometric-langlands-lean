import GLCSumActual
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
open ConeTrack (rightMaps rightRestrict rightIso)
open PathExtension EndpointPath
variable (T : Ch k)
variable (v : (full F) _⦋0⦌)
open Span.Under (pathFiber pairPath pathMap baseMap pairPath_base pairPath_run)

namespace Shorten
open Transport (meet meet_swap meet_zero meet_one)
variable {B C M : SSet.{v}} (e : B ≅ C) (y : C _⦋0⦌)
abbrev P := pathFiber e.hom y
abbrev readPath := run (pathMap e.hom y)

theorem from_start (x : (P e y).obj t) :
    (readPath e y).app t (x,Span.clock t 0) = C.map (down t.unop.len).op y := by
  have h : endpoint _ 0 ≫ readPath e y = Span.Under.fixed y _ := by
    rw [readPath,run_eval,pathMap,Category.assoc,Span.Under.forgetStart,equalizer.condition]
    rfl
  exact congrFun (NatTrans.congr_app h t) x

theorem ext {f g : M ⟶ P e y}
    (h : run (f ≫ pathMap e.hom y) = run (g ≫ pathMap e.hom y)) : f = g := by
  refine Span.Under.path_ext e.hom y ?_ h
  apply (cancel_mono e.hom).mp
  have b : Span.Under.baseMap e.hom y ≫ e.hom = pathMap e.hom y ≫ eval C 1 := by
    rw [Span.Under.baseMap,pullback.condition,pathMap,Category.assoc]
  rw [Category.assoc,Category.assoc,b,← Category.assoc,run_injective h,Category.assoc]

def trim : (P e y ⊗ I) ⊗ I ⟶ C where
  app t x := (readPath e y).app t (x.1.1,meet x.1.2 x.2)
  naturality _ _ θ := by
    funext x
    exact congrFun ((readPath e y).naturality θ) (x.1.1,meet x.1.2 x.2)

theorem trim_start : endpoint _ 0 ≫ trim e y = Span.Under.fixed y _ := by
  apply NatTrans.ext
  funext t x
  change (readPath e y).app t (x.1,meet x.2 (Span.clock t 0)) = _
  rw [meet_zero]
  exact from_start e y _

theorem trim_end : endpoint _ 1 ≫ trim e y = (readPath e y ≫ e.inv) ≫ e.hom := by
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  apply NatTrans.ext
  funext t x
  change (readPath e y).app t (x.1,meet x.2 (Span.clock t 1)) = _
  rw [meet_one]
  rfl

def contract : P e y ⊗ I ⟶ P e y :=
  pairPath e.hom y _ (trim e y) (trim_start e y) (trim_end e y)

theorem finish : endpoint _ 1 ≫ contract e y = 𝟙 _ := by
  apply ext e y
  rw [Category.assoc,contract,run_pre,pairPath_run,Category.id_comp]
  apply NatTrans.ext
  funext t x
  change (readPath e y).app t (x.1,meet (Span.clock t 1) x.2) = _
  rw [meet_swap,meet_one]
  rfl

theorem start (q : P e y ⟶ P e y) (h : run (q ≫ pathMap e.hom y) = Span.Under.fixed y _) :
    endpoint _ 0 ≫ contract e y = q := by
  apply ext e y
  rw [Category.assoc,contract,run_pre,pairPath_run,h]
  apply NatTrans.ext
  funext t x
  change (readPath e y).app t (x.1,meet (Span.clock t 0) x.2) = _
  rw [meet_swap,meet_zero]
  exact from_start e y _

end Shorten

end GLCFoundations.FieldStages.Weights.Sums
