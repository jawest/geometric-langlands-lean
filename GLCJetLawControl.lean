import GLCJetLawCocycle
import GLCJetLawSingle
import GLCJetFrameSigned

/-! A signed mixed coefficient of the composite of two descended maps. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue GLCSecondOrderControl
namespace GLCJet.Law
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1600
set_option synthInstance.maxHeartbeats 210000
open Glue
attribute [local instance] Glue.pullModule

open ChartComparison ChartForms Rectangle SecondDiagonal.Test FrameNatural
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 5200

section
variable (k R : Type) [CommRing k] [CommRing R] [Algebra k R] [Algebra ℚ R]
  {m : Type} [Fintype m] [DecidableEq m]
  (C : (m → R) →+ (Ω[R⁄k] ⊗[R] (m → R))) (c : Chart k R)
  (hc : Leibniz k R (m → R) C) (fc : GLCCurveFlat.Flat C hc) (d : ℕ)

local notation "F" => single k R C c hc
local notation "E" => edge F hc fc (self_edges k R C c hc) d

def compositeEntry (i j : m) : TripleChart.Jets k R d :=
  tripleRead F d 0 ⟨1,rfl⟩
    (((E 1 2).trans (E 0 1)) (gen (pt k R d 2) (Pi.single j 1))) i

theorem composite_eq (i j : m) : compositeEntry k R C c hc fc d i j =
    GraphShear.face k R 0 2 (via k R C c d i j) := by
  have col : tripleRead F d 2 ⟨1,rfl⟩ (gen (pt k R d 2) (Pi.single j 1)) = Pi.single j 1 := by
    letI := (Overlap.triple k R R d).toAlgebra
    have h := read_gen (pt k R d 2) (pt k R d 2) (pt_map k d 2)
      (TensorProduct.lid R (m → R)) (Pi.single j 1)
    rw [TensorProduct.lid_tmul,one_smul] at h
    refine h.trans ?_
    funext b
    by_cases hbj : b = j <;> simp [Pi.single_apply,hbj]
  rw [compositeEntry,cocycle,read_edge,col,Matrix.mulVecLin_apply]
  exact congrFun (Matrix.mulVec_single_one ((GraphShear.face k R 0 2).mapMatrix
    (matrix F d ⟨1,rfl⟩)) j) i

end

attribute [local instance] Triangle.planeEtale
local notation "X₀" => coordinate ℚ P 0
local notation "C₀" => connection ℚ P upper (row X₀)
local notation "HC" => rule ℚ P upper (row X₀)
theorem controlFlat : GLCCurveFlat.Flat C₀ HC := (signed_control P).2.2.2.1
local notation "G" => FrameNatural.move movedX

def signedChange : B := evalQuotient
  (compositeEntry ℚ P (gauge ℚ P C₀ G) usual (gauge_rule ℚ P C₀ G HC)
    (gauge_flat ℚ P C₀ G HC controlFlat) 2 0 0 -
   compositeEntry ℚ P C₀ other HC controlFlat 2 0 0)

theorem signed_composite :
    signedChange = -(s*t) ∧ signedChange ≠ 0 ∧ signedChange ≠ s*t := by
  rw [signedChange,composite_eq,composite_eq,← map_sub]
  exact FrameNatural.signed

end
end GLCJet.Law
