import GLCJetCubicEdges

namespace GLCJet.Cubic
open EtalePolynomialFaces
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]
variable {m : Type*} [Fintype m] [DecidableEq m]
local notation "L" => LocalChart.left k A 2
local notation "R" => LocalChart.right k A 2
local notation "p" => pt k A

theorem cocycle (x : A) (U Q C : Matrix m m A) (d e : A → A)
    (h : ∀ a, R a - L a - (R x - L x) * L (d a) - (R x - L x)^2 * L (e a) = 0)
    (hq : Q + Q = U.map d + U*U)
    (h21 : C+C+C = U.map e + U * U.map d + Q * U)
    (h12 : C+C+C = Q.map d + U * Q) :
    actualCocycle k A 3 (transport k A x U Q C) := by
  have q := congrArg (p 0).mapMatrix hq
  have a := congrArg (p 0).mapMatrix h21
  have b := congrArg (p 0).mapMatrix h12
  simp only [map_add,map_mul] at q a b
  have low (y : A) : p 1 y - p 0 y - s₀₁ k A x * p 0 (d y) ∈ (aug k A)^2 := by
    have g := Ideal.pow_le_pow_right (by decide : 2 ≤ 3)
      (remainder k A x y (d y) (e y) (h y))
    have v : (s₀₁ k A x)^2 * p 0 (e y) ∈ (aug k A)^2 := Ideal.mul_mem_right _ _
      (Ideal.pow_mem_pow (change_mem k A 0 1 x) 2)
    have z := add_mem g v
    rw [sub_add_cancel] at z
    exact z
  rw [actualCocycle,edge,edge,edge,
    compose (aug k A) (fourth k A) (change_mem k A 0 1 x) (change_mem k A 1 2 x)
      ((p 0).mapMatrix U) ((p 0).mapMatrix Q) ((p 0).mapMatrix C)
      ((p 1).mapMatrix U) ((p 1).mapMatrix Q) ((p 1).mapMatrix C)
      ((p 0).mapMatrix (U.map d)) ((p 0).mapMatrix (U.map e))
      ((p 0).mapMatrix (Q.map d))
      (fun i j => remainder k A x _ _ _ (h (U i j))) (fun i j => low (Q i j))
      (fun i j => change_mem k A 0 1 (C i j)) q a b]
  rw [show p 1 x - p 0 x + (p 2 x - p 1 x) = p 2 x - p 0 x by abel]

end
end GLCJet.Cubic
