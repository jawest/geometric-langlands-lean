import GLCApexLiftFilm

/-! # An additive return along the minimum of two interval parameters -/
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

variable {B : SSet.{u+1}} (f : B ⊗ I ⟶ Sweep.maps T X)

def meet (i j : I.{u}.obj t) : I.{u}.obj t :=
  SSet.stdSimplex.objMk (i.down.toOrderHom ⊓ j.down.toOrderHom)

theorem meet_zero (j : I.{u}.obj t) : meet j (Span.clock t 0) = Span.clock t 0 := by
  apply ULift.ext
  change (_ : t.unop ⟶ ⦋1⦌) = _
  ext i : 3
  exact min_eq_right (Fin.zero_le _)

theorem meet_one (j : I.{u}.obj t) : meet j (Span.clock t 1) = j := by
  apply ULift.ext
  change (_ : t.unop ⟶ ⦋1⦌) = _
  ext i : 3
  exact min_eq_left (Fin.le_last _)

theorem meet_swap (i j : I.{u}.obj t) : meet i j = meet j i := by
  unfold meet;rw [inf_comm]

def loop : (B ⊗ I) ⊗ I ⟶ Sweep.maps T X where
  app t z := ULift.up (show (H T X).obj t from (f.app t z.1).down +
    (f.app t (z.1.1,Span.clock t 0)).down - (f.app t (z.1.1,meet z.1.2 z.2)).down)
  naturality := by
    intro t s θ
    funext z
    apply ULift.ext
    have e (i : I.obj t) : (f.app s (B.map θ z.1.1,I.map θ i)).down =
        ((H T X).map θ).hom (f.app t (z.1.1,i)).down :=
      congrArg ULift.down (congrFun (f.naturality θ) (z.1.1,i))
    change (f.app s (B.map θ z.1.1,I.map θ z.1.2)).down +
      (f.app s (B.map θ z.1.1,I.map θ (Span.clock t 0))).down -
      (f.app s (B.map θ z.1.1,I.map θ (meet z.1.2 z.2))).down = ((H T X).map θ).hom (_ + _ - _)
    rw [e,e,e,map_sub,map_add];rfl

theorem loop_zero (x : (B ⊗ I : SSet).obj t) :
    (loop T X f).app t (x,Span.clock t 0) = f.app t x := by
  apply ULift.ext
  change (f.app t x).down + _ - (f.app t (x.1,meet x.2 _)).down = _
  rw [meet_zero,add_sub_cancel_right]

theorem loop_one (x : (B ⊗ I : SSet).obj t) :
    (loop T X f).app t (x,Span.clock t 1) = f.app t (x.1,Span.clock t 0) := by
  apply ULift.ext
  change (f.app t x).down + _ - (f.app t (x.1,meet x.2 _)).down = _
  erw [meet_one,add_comm,add_sub_cancel_right]

theorem loop_left (x : B.obj t) (i : I.obj t) :
    (loop T X f).app t ((x,Span.clock t 0),i) = f.app t (x,Span.clock t 0) := by
  apply ULift.ext
  change (f.app t (x,Span.clock t 0)).down + _ - (f.app t (x,meet _ i)).down = _
  rw [meet_swap,meet_zero,add_sub_cancel_right]

end GLCFoundations.FieldStages.Weights.Transport
