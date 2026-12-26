import GLCJetMomentExt

/-! Recover the base coordinate by dividing the diagonal by the signed pivot. -/
namespace GLCJet.LineSlTwo.Gr.Moment
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 2400
variable (k : Type u) [Field k] [CharZero k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S" => (R ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
open IsLocalization
variable (b : Bool)

def loc (a : S) : Localization.Away (pivot k b) := algebraMap S _ a

def half : S := algebraMap k S (2:k)⁻¹

theorem twice : (2:S)*half k = 1 := by
  unfold half
  rw [← map_ofNat (algebraMap k S) 2,← map_mul,mul_inv_cancel₀ (by norm_num : (2:k) ≠ 0),map_one]

def coord : Localization.Away (pivot k b) :=
  -(loc k b (half k) * loc k b (signed k b) * Away.invSelf (pivot k b))

theorem coord_eq :
    -2 * coord k b * loc k b (pivot k b) = loc k b (signed k b) := by
  have h : 2 * loc k b (half k) = 1 := by
    unfold loc
    rw [← map_ofNat (algebraMap S (Localization.Away (pivot k b))) 2,← map_mul,twice,map_one]
  have ht : loc k b (pivot k b) * Away.invSelf (pivot k b) = 1 := Away.mul_invSelf _
  unfold coord
  calc
    _ = (2 * loc k b (half k)) * (loc k b (pivot k b) * Away.invSelf (pivot k b)) *
        loc k b (signed k b) := by ring
    _ = _ := by rw [h,ht,one_mul,one_mul]

theorem coords_other {A : Type*} [CommRing A] (u v w a : A)
    (hu : IsUnit u) (h₂ : IsUnit (2:A)) (hc : -2*a*u = w) (hq : w^2 + 4*v*u = 0) :
    -a^2 * u = v := by
  subst w
  apply ((h₂.mul h₂).mul hu).mul_right_inj.mp
  apply sub_eq_zero.mp
  calc
    _ = -((-2*a*u)^2 + 4*v*u) := by ring
    _ = _ := by rw [hq,neg_zero]

theorem coord_other :
    -(coord k b)^2 * loc k b (pivot k b) = loc k b (pivot k (!b)) := by
  apply coords_other _ _ _ _ (Away.algebraMap_isUnit (pivot k b)) _ (coord_eq k b)
  · unfold loc
    rw [← map_ofNat (algebraMap S (Localization.Away (pivot k b))) 4,
      ← map_mul,← map_mul,← map_pow,← map_add,relation,map_zero]
  · apply isUnit_iff_exists_inv.mpr
    exact ⟨loc k b (half k), by
      unfold loc
      rw [← map_ofNat (algebraMap S (Localization.Away (pivot k b))) 2,← map_mul,twice,map_one]⟩

end
end GLCJet.LineSlTwo.Gr.Moment
