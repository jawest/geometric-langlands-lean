import GLCSpencerTwoMaps
import GLCSpencerHomRestrict
import GLCSpencerTwoResolution

/-! The chart maps on all operator-linear maps between the two copies. On maps out of the infinity generator we have to undo the change of basis. -/

namespace GLCSpencer.Two
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

open GLC1.ProjectiveLine MatCup Compare TwoChart
variable (k : Type u) [Field k]
local notation "A" => GLCPolynomialWeyl.finiteOrder k
local notation "B" => GLCLaurent.finiteOrder k
local notation "P" => Polynomial k
local notation "L" => LaurentPolynomial k
open GLCLaurent LaurentPolynomial

abbrev ChartHom := Hom k (A) (P)
abbrev EdgeHom := Hom k (B) (L)

def transfer (r : HP k →ₗ[k] HL k) (f : ChartHom k) : EdgeHom k :=
  (entries k (B) (L)).symm (r.mapMatrix (entries k (A) (P) f))

theorem transfer_entry (r : HP k →ₗ[k] HL k) (f : ChartHom k) (i j : Fin 2) :
    entries k (B) (L) (transfer k r f) i j = r (entries k (A) (P) f i j) := by
  rw [transfer,AddEquiv.apply_symm_apply]
  rfl

variable [CharZero k]

theorem restrict_chart (f : ChartHom k) (i j : Fin 2) (F : A) :
    entries k (B) (L) (transfer k (res k Side.zero) f) i j (restrict k F) =
      ((entries k (A) (P) f i j) F).toLaurent := by
  rw [transfer_entry,res_zero]

theorem restrict_infinity (f : ChartHom k) (i j : Fin 2) (F : A) :
    entries k (B) (L) (transfer k (resY k) f) i j (restrictInfinity k F * scale k) =
      invert (((entries k (A) (P) f i j) F).toLaurent) := by
  rw [transfer_entry,res_first]

theorem restrict_commutes (i : Side.{u}) (f : ChartHom k) :
    (transfer k (res k i) f).comp (twice k (rightD (dL k))) =
    transfer k (match i with | .zero => res k Side.zero | .infinity => resY k)
      (f.comp (twice k (rightD (dP k)))) := by
  apply (entries k (B) (L)).injective
  apply Matrix.ext
  intro r c
  rw [precompose,transfer_entry,transfer_entry,precompose]
  cases i
  · exact Compare.square_zero k _
  · exact square_infinity k _

end
end GLCSpencer.Two
