import GLCJetTransportConstruction
import GLCJetCommutingExtension

open Function TrivSqZeroExt
open GLCJet.FramedCurvature GLCJet.FramedCurvature.Framed
namespace GLCJet.OrdinaryTransport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 185000

variable {m : Type} [Fintype m]

theorem transport_divided_extension_right (i : Fin 2) (U : Mat m) (n : ℕ) (v : Vec m) :
    DividedPower.iterate (extensionDeriv i U) n (right v) =
      right (DividedPower.covariant i U n v) := by
  unfold DividedPower.iterate DividedPower.covariant
  rw [extension_iterate_right]
  apply TrivSqZeroExt.ext <;> simp [right, fst_smul, snd_smul]

theorem transport_mixed_extension_right (U V : Mat m) (i j : ℕ) (v : Vec m) :
    DividedPower.mixed (extensionDeriv 0 U) (extensionDeriv 1 V) i j (right v) =
      right (coefficient U V (i,j) v) := by
  unfold DividedPower.mixed coefficient
  rw [transport_divided_extension_right, transport_divided_extension_right]

/-- Composing two divided covariant coefficients under flatness multiplies
the coefficient with added bidegree by the two binomial coefficients. -/
theorem transport_coefficient_compose_flat [DecidableEq m] (U V : Mat m)
    (h : GLCCurveFlat.Flat (connection U V) (rule U V)) (i j k l : ℕ) (v : Vec m) :
    coefficient U V (i,j) (coefficient U V (k,l) v) =
      (((i+k).choose i : ℚ) * ((j+l).choose j : ℚ)) • coefficient U V (i+k,j+l) v := by
  have H := DividedPower.mixed_compose (extensionDeriv 0 U) (extensionDeriv 1 V)
    (extension_commute U V h) i j k l (right v)
  simp only [transport_mixed_extension_right] at H
  have H' := congrArg (sndHom P (Vec m)) H
  simpa only [sndHom_apply, snd_smul, right] using H'

end
end GLCJet.OrdinaryTransport
