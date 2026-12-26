import GLCJetGrKernel

/-! The two cotangent moment maps. False denotes the X chart, true the Y chart. -/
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

def x : T := Polynomial.C Polynomial.X
def t : T := Polynomial.X
def eC : S := Ideal.Quotient.mk _ (MvPolynomial.X (0:Fin 3))
def fC : S := Ideal.Quotient.mk _ (MvPolynomial.X (1:Fin 3))
def hC : S := Ideal.Quotient.mk _ (MvPolynomial.X (2:Fin 3))

omit [CharZero k] in
theorem equation : hC k ^ 2 + 4 * fC k * eC k = 0 := by
  have h : Ideal.Quotient.mk (coneIdeal k) (quad k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  simpa only [quad,map_add,map_pow,map_mul,map_ofNat,eC,fC,hC] using h

def north : S →ₐ[k] T :=
  (point k).range.val.comp (coneRange k).toAlgHom

theorem north_mk (p : R) : north k (Ideal.Quotient.mk _ p) = point k p := rfl

theorem north_e : north k (eC k) = t k := by
  rw [eC,north_mk,point_e]
  simp [cell,← Polynomial.C_mul_X_pow_eq_monomial,t]

theorem north_f : north k (fC k) = -(x k)^2 * t k := by
  rw [fC,north_mk,point_f]
  simp [cell,← Polynomial.C_mul_X_pow_eq_monomial,x,t]

theorem north_h : north k (hC k) = -2*x k*t k := by
  rw [hC,north_mk,point_h]
  simp [cell,← Polynomial.C_mul_X_pow_eq_monomial,x,t,map_ofNat]
  ring

def other : R →ₐ[k] T :=
  MvPolynomial.aeval fun i : Fin 3 =>
    if i = 0 then -(x k)^2*t k else if i = 1 then t k else 2*x k*t k

omit [CharZero k] in
theorem other_quad : other k (quad k) = 0 := by
  simp [quad,other]
  ring

def south : S →ₐ[k] T :=
  Ideal.Quotient.liftₐ _ (other k) (by
    have h : coneIdeal k ≤ RingHom.ker (other k) := by
      apply Ideal.span_le.mpr
      rintro _ rfl
      exact other_quad k
    exact fun _ ha => h ha)

omit [CharZero k] in
theorem south_e : south k (eC k) = -(x k)^2*t k := by
  change other k (MvPolynomial.X (0:Fin 3)) = _
  rw [other,MvPolynomial.aeval_X]; rfl

omit [CharZero k] in
theorem south_f : south k (fC k) = t k := by
  change other k (MvPolynomial.X (1:Fin 3)) = _
  rw [other,MvPolynomial.aeval_X]; rfl

omit [CharZero k] in
theorem south_h : south k (hC k) = 2*x k*t k := by
  change other k (MvPolynomial.X (2:Fin 3)) = _
  rw [other,MvPolynomial.aeval_X]; rfl

def chart (b : Bool) : S →ₐ[k] T := if b then south k else north k
def pivot (b : Bool) : S := if b then fC k else eC k
def signed (b : Bool) : S := if b then -hC k else hC k

theorem primary (b : Bool) : chart k b (pivot k b) = t k := by
  cases b
  · exact north_e k
  · exact south_f k

theorem secondary (b : Bool) : chart k b (pivot k (!b)) = -(x k)^2*t k := by
  cases b
  · exact north_f k
  · exact south_e k

theorem diagonal (b : Bool) : chart k b (signed k b) = -2*x k*t k := by
  cases b
  · exact north_h k
  · change south k (-hC k) = _
    rw [map_neg,south_h]; ring

omit [CharZero k] in
theorem relation (b : Bool) :
    signed k b ^ 2 + 4 * pivot k (!b) * pivot k b = 0 := by
  cases b
  · exact equation k
  · change (-hC k)^2 + 4 * eC k * fC k = 0
    rw [neg_sq,mul_right_comm]
    exact equation k

end
end GLCJet.LineSlTwo.Gr.Moment
