import GLCJetFlagIso

namespace GLCJet.LineSlTwo.Gr.Moment.Incidence
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 2200
set_option synthInstance.maxHeartbeats 140000
variable (k : Type u) [Field k] [CharZero k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S₀" => (R ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "L" => Localization.Away (x k)
variable (b : Bool)
open IsLocalization
local notation "j₀" => algebraMap T L

abbrev Patch := Localization.Away (slope k b)
def incl := algebraMap (Coord k b) (Patch k b)

theorem powers_map :
    (Submonoid.powers (slope k b)).map (paramIso k b).toMonoidHom =
      Submonoid.powers (x k) := by
  rw [Submonoid.map_powers]
  exact congrArg Submonoid.powers (to_slope k b)

def localIso : Patch k b ≃+* L :=
  IsLocalization.ringEquivOfRingEquiv (Patch k b) L (paramIso k b) (powers_map k b)

theorem local_on (a : Coord k b) :
    localIso k b (incl k b a) = j₀ (toChart k b a) :=
  IsLocalization.ringEquivOfRingEquiv_eq (S := Patch k b) (Q := L)
    (j := paramIso k b) (powers_map k b) a

/-- On the overlap the cone coordinates are unchanged and the slope is inverted.
The two formulas below uniquely determine this comparison. -/
def cross : Patch k true ≃+* Patch k false :=
  (localIso k true).trans ((Moment.overlap k).trans (localIso k false).symm)

theorem cross_on (a : Coord k true) :
    localIso k false (cross k (incl k true a)) = change k (toChart k true a) := by
  rw [cross,RingEquiv.trans_apply,RingEquiv.trans_apply,RingEquiv.apply_symm_apply,local_on]
  exact flip_on k _

theorem cross_cone (a : S₀) :
    cross k (incl k true (cone k true a)) = incl k false (cone k false a) := by
  apply (localIso k false).injective
  rw [cross_on,local_on,to_cone,to_cone]
  exact DFunLike.congr_fun (glue k) a

theorem cross_slope :
    incl k false (slope k false) * cross k (incl k true (slope k true)) = 1 := by
  apply (localIso k false).injective
  rw [map_mul,local_on,cross_on,to_slope,to_slope,change_x,map_one,xy]

theorem cross_fiber :
    cross k (incl k true (cone k true (fC k))) =
      -(incl k false (slope k false))^2 * incl k false (cone k false (eC k)) := by
  rw [cross_cone,← map_pow,← map_neg,← map_mul]
  exact congrArg (incl k false) (solve k false).2

theorem cross_unique (r : Patch k true →+* Patch k false)
    (hc : ∀ a : S₀, r (incl k true (cone k true a)) = incl k false (cone k false a))
    (hs : incl k false (slope k false) * r (incl k true (slope k true)) = 1) :
    r = (cross k).toRingHom := by
  apply loc_ext (slope k true)
  apply coord_ext
  · intro a; exact (hc a).trans (cross_cone k a).symm
  · exact (show IsUnit (incl k false (slope k false)) from Away.algebraMap_isUnit _).mul_right_inj.mp
      (hs.trans (cross_slope k).symm)

end
end GLCJet.LineSlTwo.Gr.Moment.Incidence
