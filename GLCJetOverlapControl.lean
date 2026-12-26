import GLCJetFrameSigned
import GLCJetOverlapRestriction

/-! The nonlinear gauge correction survives restriction to D(1+x). -/
open MvPolynomial GLCSecondOrderControl
namespace GLCJet.Overlap
open ChartComparison ChartForms Rectangle SecondDiagonal.Test FrameNatural
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 1600
set_option synthInstance.maxHeartbeats 210000
attribute [local instance] Triangle.planeEtale

def denominator : P := 1 + X 0
local notation "L" => LocalChart.left ℚ P 2
local notation "OpenRing" => Localization.Away denominator

theorem killed {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (d : ℕ) (a : A) (z : LocalChart.Jets k A d)
    (h : pair k A (Localization.Away a) d z = 0) :
    ∃ n : ℕ, LocalChart.left k A d a ^ n * z = 0 := by
  rw [principal,RingHom.comp_apply] at h
  have hz : algebraMap _ (LocalChart.LeftLoc k A d a) z = 0 :=
    (LocalChart.localizationEquiv k A d a).injective (h.trans (map_zero _).symm)
  obtain ⟨⟨_,n,rfl⟩,h'⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers
    (LocalChart.left k A d a)) (LocalChart.LeftLoc k A d a) z).mp hz
  exact ⟨n,h'⟩

local notation "C₀" => connection ℚ P upper (row (coordinate ℚ P 0))

def changeEntry : LocalChart.Jets ℚ P 2 :=
  via ℚ P (gauge ℚ P C₀ (move movedX)) usual 2 0 0 - via ℚ P C₀ other 2 0 0

theorem signed_open : sample changeEntry = -(s*t) ∧ pair ℚ P OpenRing 2 changeEntry ≠ 0 := by
  refine ⟨signed.1,?_⟩
  intro h
  obtain ⟨n,hn⟩ := killed 2 denominator changeEntry h
  have e : sample (L denominator) = 1 := by
    change sample ((L).toRingHom denominator) = 1
    rw [sample_left]
    simp [eval0,denominator]
  have g := congrArg sample hn
  rw [map_mul,map_pow,e,one_pow,one_mul,map_zero] at g
  exact signed.2.1 g

end
end GLCJet.Overlap
