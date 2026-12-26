import GLCJetCurlCover
import GLCJetLawControl

/-! On the rational plane the normalized invertible jet
1 + x_L (y_R - y_L) induces x dy. The two paths read +1 and 0.
Exchanging the paths reverses the obstruction. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Curl
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 2500
set_option synthInstance.maxHeartbeats 220000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule

open SecondDiagonal.Test Rectangle
attribute [local instance] Triangle.planeEtale
local notation "x₀" => coordinate ℚ P 0
local notation "y₀" => coordinate ℚ P 1
local notation "X" => axis ℚ P 0
local notation "Y" => axis ℚ P 1
local notation "J" => Jets ℚ P 2
local notation "l" => left ℚ P 2
local notation "r" => right ℚ P 2

def bad : Matrix Unit Unit J :=
  Matrix.of fun _ _ => l 1 * r 1 + l x₀ * r y₀ - l (x₀ * y₀) * r 1

theorem normalized : (aug ℚ P 2).toRingHom.mapMatrix bad = 1 := by
  apply Matrix.ext
  rintro ⟨⟩ ⟨⟩
  change aug ℚ P 2 (l 1 * r 1 + l x₀ * r y₀ - l (x₀ * y₀) * r 1) = _
  simp only [map_sub,map_add,map_mul,aug_left,aug_right,Matrix.one_apply_eq,mul_one,add_sub_cancel_right]

theorem invertible : IsUnit bad := by
  apply Glue.jet_unit ℚ P 2
  apply Matrix.ext
  rintro ⟨⟩ ⟨⟩
  have eq (b : P) : GraphShear.cut ℚ P (Nat.zero_le 2) (r b) =
      GraphShear.cut ℚ P (Nat.zero_le 2) (l b) := by
    change Ideal.Quotient.mk (KaehlerDifferential.ideal ℚ P ^ (0+1)) ((1:P) ⊗ₜ[ℚ] b) =
      Ideal.Quotient.mk _ (b ⊗ₜ[ℚ] (1:P))
    apply Ideal.Quotient.eq.mpr
    rw [pow_one]
    change Algebra.TensorProduct.lmul' (S := P) ℚ ((1:P) ⊗ₜ[ℚ] b - b ⊗ₜ[ℚ] (1:P)) = 0
    simp
  simp only [bad,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,Matrix.one_apply_eq,
    map_sub,map_add,map_mul,eq,map_one,one_mul,mul_one,add_sub_cancel_right]

theorem sampleX : bad.map (speed X) = 0 := by
  apply Matrix.ext
  rintro ⟨⟩ ⟨⟩
  simp only [bad,Matrix.map_apply,Matrix.of_apply,map_sub,map_add,speed_pure,
    axis_coordinate,Derivation.map_one_eq_zero,Matrix.zero_apply]
  simp

theorem sampleY : bad.map (speed Y) = Matrix.of (fun _ _ => x₀) := by
  apply Matrix.ext
  rintro ⟨⟩ ⟨⟩
  simp only [bad,Matrix.map_apply,Matrix.of_apply,map_sub,map_add,speed_pure,
    axis_coordinate,Derivation.map_one_eq_zero]
  simp

theorem signed : (corner X Y bad - corner Y X bad) () () = 1 ∧
    (corner Y X bad - corner X Y bad) () () = -1 := by
  rw [difference X Y bad normalized,difference Y X bad normalized,sampleX,sampleY]
  simp [mixed,axis_coordinate]

theorem fails : ¬ GraphShear.cocycle ℚ P bad := by
  intro h
  have hz := vanishes X Y bad (axis_commute ℚ P) normalized h
  have ht := signed.1
  rw [difference X Y bad normalized,hz,Matrix.zero_apply] at ht
  exact zero_ne_one ht

end
end GLCJet.Curl
