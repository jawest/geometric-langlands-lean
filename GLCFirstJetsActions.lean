import GLCFirstJetsSplit

open Algebra TensorProduct KaehlerDifferential
open scoped GLCJet.Diagonal
namespace GLCJet.Diagonal
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 300000

variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]

local notation "J" => Parts k A
local notation "O" => Ω[A⁄k]
local notation "E" => splitEquiv k A

theorem source_action (a : A) (r : A) (w : O) :
    (E).symm (left k A a * (E) ⟨r, w⟩) = ⟨a*r, a • w⟩ := by
  rw [← splitEquiv_left k A a, ← (E).map_mul, RingEquiv.symm_apply_apply]
  apply TrivSqZeroExt.ext
  · rfl
  · change a • w + r • (0 : O) = a • w
    rw [smul_zero, add_zero]

theorem target_action (a : A) (r : A) (w : O) :
    (E).symm (right k A a * (E) ⟨r, w⟩) = ⟨a*r, a • w + r • D k A a⟩ := by
  rw [← splitEquiv_right k A a, ← (E).map_mul, RingEquiv.symm_apply_apply]
  rfl

end
end GLCJet.Diagonal
