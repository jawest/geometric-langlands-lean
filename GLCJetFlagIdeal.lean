import GLCJetFlagLine

namespace GLCJet.LineSlTwo.Gr.Moment.Incidence
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 2200
variable (k : Type u) [Field k] [CharZero k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S" => (R ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "L" => Localization.Away (x k)
variable (b : Bool)

def diag := half k * signed k b

theorem twice_diag : 2 * diag k b = signed k b := by
  rw [diag,← mul_assoc,twice,one_mul]

theorem chart_diag : chart k b (diag k b) = -(x k)*t k := by
  have hu : IsUnit (2 : T) := by
    have e := congrArg (chart k b) (twice k)
    rw [map_mul,map_ofNat,map_one] at e
    exact isUnit_iff_exists_inv.mpr ⟨_,e⟩
  apply hu.mul_right_inj.mp
  have e := congrArg (chart k b) (twice_diag k b)
  rw [map_mul,map_ofNat,diagonal] at e
  rw [e]; ring

open Polynomial
/-- Incidence ideal inside the polynomial chart over the nilpotent cone. -/
def equations : Ideal (Polynomial S) :=
  Ideal.span {C (diag k b) + C (pivot k b)*X, C (pivot k (!b)) - C (diag k b)*X}

omit [CharZero k] in
theorem equations_iff {A : Type*} [CommRing A] (r : Polynomial S →+* A) :
    equations k b ≤ RingHom.ker r ↔
    r (C (diag k b)) + r (C (pivot k b))*r X = 0 ∧
    r (C (pivot k (!b))) - r (C (diag k b))*r X = 0 := by
  simp [equations,Ideal.span_insert,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]

omit [CharZero k] in
theorem represents {A : Type*} [CommRing A] (r : Polynomial S →+* A) :
    equations k b ≤ RingHom.ker r ↔
      incident b (r X) (r (C (half k*hC k))) (r (C (eC k))) (r (C (fC k))) := by
  rw [equations_iff,criterion]
  cases b <;> simp [diag,signed,pivot]

abbrev Coord := Polynomial S ⧸ equations k b
def out : Polynomial S →+* Coord k b := Ideal.Quotient.mk (equations k b)
def cone : S →+* Coord k b := (out k b).comp C
def slope := out k b X

omit [CharZero k] in
theorem universal :
    incident b (slope k b) (cone k b (half k*hC k)) (cone k b (eC k)) (cone k b (fC k)) :=
  (represents k b (out k b)).mp fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h

omit [CharZero k] in
theorem solve :
    cone k b (diag k b) = -slope k b * cone k b (pivot k b) ∧
    cone k b (pivot k (!b)) = -(slope k b)^2 * cone k b (pivot k b) := by
  have h := (equations_iff k b (out k b)).mp
    (show equations k b ≤ RingHom.ker (out k b) from
      fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h)
  change cone k b (diag k b) + cone k b (pivot k b)*slope k b = 0 ∧
    cone k b (pivot k (!b)) - cone k b (diag k b)*slope k b = 0 at h
  constructor
  · linear_combination h.1
  · linear_combination h.2 + slope k b*h.1

def param : Polynomial S →+* T := eval₂RingHom (chart k b).toRingHom (x k)

theorem param_C (a : S) : param k b (C a) = chart k b a := eval₂_C _ _
theorem param_X : param k b X = x k := eval₂_X _ _

theorem param_kills : equations k b ≤ RingHom.ker (param k b) := by
  rw [equations_iff,param_C,param_C,param_C,param_X,chart_diag,primary,secondary]
  constructor <;> ring

def toChart : Coord k b →+* T :=
  Ideal.Quotient.lift _ (param k b) fun _ h => param_kills k b h

theorem to_cone (a : S) : toChart k b (cone k b a) = chart k b a := param_C k b a
theorem to_slope : toChart k b (slope k b) = x k := param_X k b

end
end GLCJet.LineSlTwo.Gr.Moment.Incidence
