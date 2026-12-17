import GLCProjectiveEffectiveInverse
import GLCProjectiveLiftUnits

/-! Projective presentations of the actual affine pullbacks suffice to
construct lifted frames, using the existing square-zero basis-lifting
theorem. Compatibility with the specified reduced coordinate is checked. -/

open CategoryTheory Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Effective
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
open Polynomial TwoChart InfLine

abbrev chartRing (k : Type u) [Field k] := DualNumber k[X]

/-- The affine pullback is independently identified with an associated
projective module sheaf. The reduced chart coordinate is a coordinate on
the quotient by the square-zero ideal, not a lifted free frame. -/
structure ProjectiveChart (k : Type u) [Field k] (S : (space k).Modules) (i : Side.{u}) where
  module : ModuleCat.{u} (chartRing k)
  proj : Module.Projective (chartRing k) module
  presented : (pull (chart k i)).obj S ≅ tilde module
  red : Reduction (thick k[X]) module

/-- Build the presented chart directly from a reduced frame on P/IP. -/
def projectiveChartOfQuotient {k : Type u} [Field k] {S : (space k).Modules} {i : Side.{u}}
    (P : ModuleCat.{u} (chartRing k)) [Module.Projective (chartRing k) P]
    (presented : (pull (chart k i)).obj S ≅ tilde P)
    (q : (P ⧸ (RingHom.ker (thick k[X]).π • (⊤ : Submodule (chartRing k) P))) ≃+ k[X])
    (hq : ∀ (a : chartRing k) x, q (a • x) = a.fst * q x) :
    ProjectiveChart k S i :=
  ⟨P, inferInstance, presented, fromQuotient (thick k[X]) q hq⟩

variable {k : Type u} [Field k] {S : (space k).Modules} {i : Side.{u}}
  (P : ProjectiveChart k S i)

def liftedCoordinate (m : Lift P.red) : P.module ≃ₗ[chartRing k] ModuleCat.of (chartRing k) (chartRing k) :=
  letI := P.proj
  (trivialize P.red m).symm

theorem liftedCoordinate_reduces (m : Lift P.red) (s : P.module) :
    (liftedCoordinate P m s).fst = P.red.read s := by
  letI := P.proj
  exact coord_read P.red m s

def liftedChartFrame (m : Lift P.red) : (pull (chart k i)).obj S ≅ dualChartLine k :=
  P.presented ≪≫ GLCAffineTildeFunctor.sheafIso (liftedCoordinate P m)

theorem liftedChartFrame_change (m n : Lift P.red) :
    (liftedChartFrame P m).inv ≫ (liftedChartFrame P n).hom =
      (GLCAffineTildeFunctor.sheafIso (liftedCoordinate P m)).inv ≫
        (GLCAffineTildeFunctor.sheafIso (liftedCoordinate P n)).hom := by
  simp [liftedChartFrame]

def liftRatio (m n : Lift P.red) : UnitsOne (thick k[X]) :=
  letI := P.proj
  ratio P.red m n

theorem liftedCoordinate_ratio (m n : Lift P.red) (a : chartRing k) :
    liftedCoordinate P n ((liftedCoordinate P m).symm a) =
      a * (liftRatio P m n).val.val := by
  letI := P.proj
  change (trivialize P.red n).symm ((trivialize P.red m) a) =
    a * ((trivialize P.red n).symm m.val)
  rw [trivialize_apply, map_smul, smul_eq_mul]

theorem liftedChartFrame_change_scale (m n : Lift P.red) :
    (liftedChartFrame P m).inv ≫ (liftedChartFrame P n).hom = scale (liftRatio P m n).val.val := by
  rw [liftedChartFrame_change]
  apply hom_ext_of_numerator (ModuleCat.of (chartRing k) (chartRing k))
  intro a
  let E := GLCAffineTildeFunctor.sheafIso (liftedCoordinate P m)
  let F := GLCAffineTildeFunctor.sheafIso (liftedCoordinate P n)
  let U := ModuleCat.of (chartRing k) (chartRing k)
  have he : E.inv.val.app (op ⊤) (numerator U ⊤ a) =
      numerator P.module ⊤ ((liftedCoordinate P m).symm a) :=
    GLCAffineTildeFunctor.sheafIso_const (liftedCoordinate P m).symm ⊤ a 1
      (fun _ _ => Submonoid.one_mem _)
  have hf (z : P.module) : F.hom.val.app (op ⊤) (numerator P.module ⊤ z) =
      numerator U ⊤ (liftedCoordinate P n z) :=
    GLCAffineTildeFunctor.sheafIso_const (liftedCoordinate P n) ⊤ z 1
      (fun _ _ => Submonoid.one_mem _)
  change F.hom.val.app (op ⊤) (E.inv.val.app (op ⊤) (numerator U ⊤ a)) = _
  rw [he, hf, scale_num, liftedCoordinate_ratio, mul_comm a]

section Reconstruction

variable {k : Type u} [Field k] {S : (space k).Modules}
    (P : ∀ i : Side.{u}, ProjectiveChart k S i)

/-- A free chart frame is produced by choosing just a lift of 1 in the
specified quotient coordinate and applying the projective lifting proof. -/
def inferredFrames (i : Side.{u}) : (pull (chart k i)).obj S ≅ dualChartLine k :=
  liftedChartFrame (P i) (pick (P i).red)

def reconstructProjective : S ≅ glued k (normalizedWeights (extractedTransition (inferredFrames P))) :=
  reconstructLine (inferredFrames P)

theorem reconstructProjective_chart (i : Side.{u}) :
    (pull (chart k i)).map (reconstructProjective P).hom ≫
      (chartIso k (normalizedWeights (extractedTransition (inferredFrames P))) i).hom =
      (inferredFrames P i).hom :=
  reconstructLine_chart (inferredFrames P) i

end Reconstruction

end
end GLC1.ProjectiveLine.Effective
