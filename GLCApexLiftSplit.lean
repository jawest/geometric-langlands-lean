import GLCApexLiftInitial

/-! # The endpoint pullback of the strict family map -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Transport
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule

variable {k : Type u} [Field k] (T X : Ch k) {m n p q : ℕ} {t s : SimplexCategoryᵒᵖ}
open Cocones.Assembly PathExtension EndpointPath

open Span.Under (Malcev Split pathFiber pairPath pathMap baseMap)
def addition : Malcev (fiber T X) where
  op {t} a b c := Sweep.affine T X (n := t.unop.len) a c b
  natural {s _} θ a b c := Sweep.affine_pull T X (n := s.unop.len) a c b (arr θ.unop)
  left {t} x y := Sweep.first_cancel T X (n := t.unop.len) x y
  right {t} x y := Sweep.second_cancel T X (n := t.unop.len) x y

abbrev retract := Sweep.recover T X ≫ strictFamily T X

def split : Split (strictFamily T X) where
  M := addition T X
  r := Sweep.recover T X
  retract := Sweep.recover_strict T X
  H := (addition T X).combine (hold _ ≫ retract T X) (Sweep.contract T X) (hold _)
  start := by
    apply NatTrans.ext
    funext t x
    exact (congrArg (fun z => (addition T X).op ((retract T X).app t x) z x)
      (congrFun (NatTrans.congr_app (Sweep.contract_zero T X) t) x)).trans ((addition T X).right _ _)
  finish := by
    apply NatTrans.ext
    funext t x
    exact (congrArg (fun z => (addition T X).op ((retract T X).app t x) z x)
      (congrFun (NatTrans.congr_app (Sweep.contract_one T X) t) x)).trans ((addition T X).left _ _)

variable (v : (fiber T X) _⦋0⦌)
abbrev small := pathFiber (strictFamily T X) v
abbrev pathsAt := pathFiber (Sweep.toCocones T X) v

theorem small_contracts : Reflection.contracts (small T X v) :=
  ⟨(split T X).center v,(split T X).contract v,
    (split T X).contract_start v,(split T X).contract_end v⟩

end GLCFoundations.FieldStages.Weights.Transport
