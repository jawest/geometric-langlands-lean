import GLCTorusCut

/-! # The bidegree Leibniz identities, including the Koszul sign -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCTorusAW
noncomputable section
universe u
open GLCTorusFrame GLCTorusTotal GLCFoundations
variable (k : Type u) [Field k] {m n p q r s t : ℕ}

open ExteriorAlgebra
def wedge (h : p+r=n) (e : q+s=t) (x : Piece k p q) (y : Piece k r s) : Piece k n t :=
  (-1:ℤ)^(q*r) • (⟨block k h x.val y.val, by
    subst t
    rw [Piece, exteriorPower, pow_add]
    exact Submodule.mul_mem_mul (actualPull_degree k _ x.property)
      (actualPull_degree k _ y.property)⟩ : Piece k n t)

theorem wedge_val (h : p+r=n) (e : q+s=t) (x : Piece k p q) (y : Piece k r s) :
    (wedge k h e x y).val = (-1:ℤ)^(q*r) • block k h x.val y.val := rfl

theorem h_sign (p q r : ℕ) :
    (-1:ℤ)^(q*r+p) = (-1:ℤ)^(p+q+q*(r+1)) := by
  rw [show p+q+q*(r+1) = q*r+p+2*q by ring, pow_add _ _ (2*q), pow_mul _ 2 q]
  simp

theorem horizontal (h : p+r=n) (e : q+s=t) (x : Piece k p q) (y : Piece k r s) :
    Hdiff k (wedge k h e x y) =
      wedge k (AlexanderWhitney.left h) e (Hdiff k x) y +
      (-1:ℤ)^(p+q) • wedge k (AlexanderWhitney.right h) e x (Hdiff k y) := by
  have z (a : ℤ) (v : Actual k n) : faces k (a • v) = a • faces k v := by
    simp only [faces, map_zsmul, Finset.smul_sum, smul_comm a]
  apply Subtype.ext
  change _ = (wedge k _ _ _ _).val + (-1:ℤ)^(p+q) • (wedge k _ _ _ _).val
  rw [Hdiff_val, wedge_val, z, faces_block, smul_add, wedge_val, wedge_val, Hdiff_val,
    Hdiff_val, smul_smul, smul_smul, ← pow_add, ← pow_add, h_sign]

theorem vertical (h : p+r=n) (e : q+s=t) (x : Piece k p q) (y : Piece k r s) :
    Vdiff k (wedge k h e x y) =
      wedge k h (AlexanderWhitney.left e) (Vdiff k x) y +
      (-1:ℤ)^(p+q) • wedge k h (AlexanderWhitney.right e) x (Vdiff k y) := by
  apply Subtype.ext
  change _ = (wedge k _ _ _ _).val + (-1:ℤ)^(p+q) • (wedge k _ _ _ _).val
  rw [Vdiff_val, wedge_val, map_zsmul, forms_block, wedge_val, wedge_val, Vdiff_val, Vdiff_val]
  simp only [block, map_zsmul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, ← pow_add]
  subst n
  ring_nf

end
end GLCTorusAW
