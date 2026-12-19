import GLCTailChartSweep
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.TailChart
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open ChartColimit
open FiniteSubcomplex
open CategoryTheory.Limits
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

open MonoidalCategory EndpointPath
open CoherentNerve.Span (reverse)
variable (J : Type)

def movie : reverse (shape (Site J)) ⊗ I ⟶ reverse (shape (Site J)) where
  app t z := ULift.up (shiftWord (n:=t.unop.len) (J:=J) z.1.down (Cylinder.revTime.{1,1} z.2))
  naturality := by
    intro r s θ
    funext z
    change ULift.up (shiftWord (n:=s.unop.len) (J:=J) _
      (Cylinder.revTime.{1,1} (I.map θ z.2))) = _
    rw [Cylinder.revTime_map]
    rfl

def closure : Envelope.Closure (onShape (ray J)) where
  r := onShape (level J)
  back := rfl
  sweep := movie J
  first := by
    intro t z
    apply ULift.ext
    exact CategoryTheory.Functor.ext (fun _ => rfl)
      (fun _ _ _ => unique (J:=J) _ _)
  last := by
    intro t z
    apply ULift.ext
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro i j f
    rw [eqToHom_refl,eqToHom_refl,id_comp,comp_id]
    exact still _
  fixed := by
    intro t z b
    apply ULift.ext
    refine CategoryTheory.Functor.ext (fun i => ?_) ?_
    · change stop ((ray J).obj (z.down.obj i)) _ = _
      unfold stop
      split <;> rfl
    intro i j f
    apply (cancel_mono (eqToHom (show _ = (ray J).obj (z.down.obj j) from by
      change stop ((ray J).obj (z.down.obj j)) ((Cylinder.revTime.{1,1} b).down.toOrderHom j) = _
      unfold stop
      split <;> rfl))).mp
    exact unique _ _

end GLCFoundations.TailChart
