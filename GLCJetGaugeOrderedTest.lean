import GLCJetGaugePoints
import GLCJetGaugeEvaluation

open Algebra Matrix.GeneralLinearGroup GLCJet.SecondDiagonal
open GLCJet.SecondDiagonal.Test GLCSecondOrderControl
namespace GLCJet.GaugeTransport.Shear
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

abbrev T := Three ℚ P
local instance gaugeTRing : CommRing T :=
  Algebra.TensorProduct.instCommRing
abbrev quotientIdeal : Ideal T := totalIdeal ℚ P ^ 3
abbrev Q := T ⧸ quotientIdeal
local instance gaugeQRing : CommRing Q := Ideal.Quotient.commRing quotientIdeal
local instance gaugeBRing : CommRing B := TrivSqZeroExt.commRing

def ev : Q →+* B := evalQuotient
def readG : Matrix.GeneralLinearGroup (Fin 2) Q →*
    Matrix.GeneralLinearGroup (Fin 2) B := map ev

theorem evaluatePoint (i : Fin 3) :
    ev.comp (pointRing ℚ P 2 i) = (E i).toRingHom :=
  RingHom.ext (read_point_scalar i)

theorem read_path (i j : Fin 3) :
    readG (along ℚ P 2 i j G) =
      (map (E i).toRingHom G)⁻¹ * map (E j).toRingHom G := by
  unfold readG
  rw [evaluate_along, evaluatePoint, evaluatePoint]

private theorem map_product {R S : Type} [CommRing R] [CommRing S]
    (F : R →+* S) (a b : R) : map F (upper a * lower b) = upper (F a) * lower (F b) := by
  rw [map_mul,map_upper,map_lower]

private theorem map_G (F : P →+* B) :
    map F G = upper (F (MvPolynomial.X 0)) * lower (F (MvPolynomial.X 1)) :=
  map_product F _ _

theorem ev0 : map (E 0).toRingHom G = 1 := by
  rw [map_G]
  change upper (eval0 (MvPolynomial.X 0)) * lower (eval0 (MvPolynomial.X 1)) = _
  simp [eval0]
theorem ev1 : map (E 1).toRingHom G = upper s := by
  rw [map_G]
  change upper (eval1 (MvPolynomial.X 0)) * lower (eval1 (MvPolynomial.X 1)) = _
  simp [eval1]
theorem ev2 : map (E 2).toRingHom G = upper s * lower t := by
  rw [map_G]
  change upper (eval2 (MvPolynomial.X 0)) * lower (eval2 (MvPolynomial.X 1)) = _
  simp [eval2]

theorem read01 : readG (along ℚ P 2 0 1 G) = upper s := by
  calc
    _ = (map (E 0).toRingHom G)⁻¹ * map (E 1).toRingHom G := read_path 0 1
    _ = 1⁻¹ * upper s := congrArg₂ (fun a b => a⁻¹*b) ev0 ev1
    _ = _ := by simp

theorem read12 : readG (along ℚ P 2 1 2 G) = lower t := by
  calc
    _ = (map (E 1).toRingHom G)⁻¹ * map (E 2).toRingHom G := read_path 1 2
    _ = (upper s)⁻¹ * (upper s * lower t) := congrArg₂ (fun a b => a⁻¹*b) ev1 ev2
    _ = _ := by simp

theorem read02 : readG (along ℚ P 2 0 2 G) = upper s * lower t := by
  calc
    _ = (map (E 0).toRingHom G)⁻¹ * map (E 2).toRingHom G := read_path 0 2
    _ = 1⁻¹ * (upper s * lower t) := congrArg₂ (fun a b => a⁻¹*b) ev0 ev2
    _ = _ := by simp

theorem read02_mixed : (readG (along ℚ P 2 0 2 G)) 0 0 = 1+s*t := by
  rw [read02,forward00]

theorem reversed_short_edges_00 :
    (readG (along ℚ P 2 1 2 G * along ℚ P 2 0 1 G)) 0 0 = 1 := by
  rw [map_mul,read12,read01,reversed00]

theorem ordered_cocycle_detected :
    along ℚ P 2 1 2 G * along ℚ P 2 0 1 G ≠ along ℚ P 2 0 2 G := by
  intro eq
  have h := congrArg (fun z => (readG z) 0 0) eq
  change (readG (along ℚ P 2 1 2 G * along ℚ P 2 0 1 G)) 0 0 =
    (readG (along ℚ P 2 0 2 G)) 0 0 at h
  rw [reversed_short_edges_00,read02_mixed] at h
  exact mixed_nonzero (add_left_cancel (show 1+s*t=1+0 by simpa only [add_zero] using h.symm))

end
end GLCJet.GaugeTransport.Shear
