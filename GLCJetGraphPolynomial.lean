import GLCJetGraphTransport
import GLCJetActualMatrixCocycle

/-! Apply the published polynomial-chart uniqueness theorem. This result
takes both transports as input and makes no assertion of existence. -/
namespace GLCJet.GraphShear
open KaehlerDifferential CoefficientJet PolyCoordinates
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable (k : Type u) [CommRing k] [Algebra ℚ k] (σ : Type v)
variable {m n : Type w} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
local notation "B" => MvPolynomial σ k

theorem polynomial_naturality {d : ℕ} (hd : 1 ≤ d)
    (P : Matrix m m (ActualPairJet k σ d)) (Q : Matrix n n (ActualPairJet k σ d))
    (hp : actualMatrixCocycle k σ d P) (hq : actualMatrixCocycle k σ d Q)
    (hp0 : (jetRestrict k σ (Nat.zero_le d)).mapMatrix P = 1)
    (hq0 : (jetRestrict k σ (Nat.zero_le d)).mapMatrix Q = 1)
    (U : Matrix m m (Ω[B⁄k])) (V : Matrix n n (Ω[B⁄k]))
    (hp1 : (jetRestrict k σ hd).mapMatrix P = first k B U)
    (hq1 : (jetRestrict k σ hd).mapMatrix Q = first k B V)
    (H : Matrix n m B) (hH : ∀ i j, errorForm k B U V H i j = 0) :
    Q * H.map (LocalChart.right k B d) = H.map (LocalChart.left k B d) * P :=
  natural_of_unique k B hd
    (actual_matrix_cocycle_first_jet_unique k σ d hd)
    P Q hp hq hp0 hq0 U V hp1 hq1 H hH

end
end GLCJet.GraphShear
