import GLCRelativeLoopColimit
import GLCRelativeStageSigns

/-! A single supplied non-strict coherent triangle induces a genuinely
commutative triangle on based right loop classes. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.RightLoop
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve ConeTrack Moore
variable {k : Type u} [Field k] {A X Y : Ch k}

open FieldStages.Weights.Telescope.Compact (push push_apply push_zero)
open RelativeStage
variable {Z : Ch k}

theorem track_action {f : X ⟶ Y} {g : Y ⟶ Z} {l : X ⟶ Z} (w : Track f g l)
    (x : Loops A X) : Based (send l x) (send g (send f x)) := by
  letI := mappingSimplicialCategory (A:=ModuleCat.{u} k) k
  have e : gen l = gen (f ≫ g) := (gen_triangle f g l w.simplex w.faces).trans
    (gen_comp f g).symm
  have h := ((mappingGen_eq_iff k l (f ≫ g)).mp e).some
  rw [based_iff,send_cls,send_cls,send_cls,push_apply]
  apply (read 1 A Z).injective
  funext r
  rw [read_push,read_push,h.homologyMap_eq]

theorem track_class {f : X ⟶ Y} {g : Y ⟶ Z} {l : X ⟶ Z} (w : Track f g l) :
    induced (A:=A) l = induced g ∘ induced f := by
  funext x
  induction x using Quotient.inductionOn with | _ x =>
  exact (name_eq _ _).mpr (track_action w x)

/-- A triangle supplies the factorization only up to its actual track.
Any eventual relative equality at the factoring vertex may now be tested
on the single long map, including where strict factorization fails. -/
theorem track_meet {J : Type u} [SmallCategory J] [IsFiltered J] (D : J ⥤ Ch k)
    (a : PerfectNerve.Good A) {i j : J}
    {f : X ⟶ Y} {g : Y ⟶ D.obj i} {l : X ⟶ D.obj i} (w : Track f g l)
    (x : Loops A X) (y : Loops A (D.obj j)) :
    Based (send (leg D i) (send l x)) (send (leg D j) y) ↔
      ∃ t, ∃ (p : i ⟶ t) (r : j ⟶ t),
        Based (send (D.map p) (send g (send f x))) (send (D.map r) y) := by
  rw [← meet D a (i:=i) (j:=j),based_iff,based_iff,send_cls,send_cls (leg D i),
    (based_iff _ _).mp (track_action w x)]

namespace LateTest
open RelativeStage.Late
open SignedSpan.Rational (line)
theorem not_strict : f ≫ g ≫ q.ι.app 0 ≠ l ≫ q.ι.app 0 := by
  intro e
  have a := signed late
  rw [late.differential,e,sub_self] at a
  simp [scalar] at a

theorem class_vanish {A : Ch ℚ} (x : Loops A line) :
    Based (send (g ≫ q.ι.app 0) (send f x)) (unit A T) := by
  refine (based_iff _ _).mpr (Eq.trans ?_ (unit_cls (A:=A) (X:=T)).symm)
  rw [← (based_iff _ _).mp (track_action late x),send_cls,
    leg_zero,loss.2.1,push_zero]
end LateTest

end GLCFoundations.FilteredField.RightLoop
