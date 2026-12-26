import GLCJetWeylOrder
namespace GLCJet.PolynomialLine.Action.Laws
open GLCPolynomialWeyl Finset
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 1400
attribute [local instance] instFormallyEtaleB

/-- See in_range for the recursive commutator characterization. -/
abbrev Ops := (rep 0).range

def present : Weyl ℚ ≃ₐ[ℚ] Ops := AlgEquiv.ofInjective (rep 0) faithful
def Q (i : ℕ) : Ops := present (divided i)
def mulOperator (b : B) : Ops := present (includeB b)

theorem eval_mul (b f : B) : (mulOperator b).val f = b*f := coeff_apply 0 b f

theorem eval_Q (f : B) (n : ℕ) (i : Fin (n+1)) :
    (Q i.val).val f = readAt n i (LocalChart.right ℚ B n f) :=
  (right_read f n i).symm

theorem Q_zero : Q 0 = 1 := by rw [Q,divided_zero,map_one]

theorem Q_one : Q 1 = present (D ℚ) := by simp [Q,divided]

theorem Q_mul (i j : ℕ) : Q i * Q j = (i+j).choose j • Q (i+j) := by
  rw [Q,Q,Q,← map_mul,product,map_nsmul]

theorem Q_X (i : ℕ) :
    Q (i+1) * mulOperator x = mulOperator x * Q (i+1) + Q i := by
  rw [mulOperator,coeff_x,Q,Q,← map_mul,coordinate,map_add,map_mul]

theorem commute (i : ℕ) (g : B) :
    Q i * mulOperator g =
      ∑ p ∈ antidiagonal i, mulOperator ((Q p.2).val g) * Q p.1 := by
  apply present.symm.injective
  simp only [Q,mulOperator,map_mul,map_sum,AlgEquiv.symm_apply_apply]
  apply faithful
  apply LinearMap.ext
  intro f
  simp only [map_sum,map_mul,LinearMap.sum_apply,Module.End.mul_apply,coeff_apply]
  refine (Leibniz 0 g f i).symm.trans ?_
  apply sum_congr rfl
  intro p _
  exact mul_comm _ _

/-- Composition acts on the right input first. The inner coefficient
g is differentiated, while the outer coefficient b passes through. -/
theorem ordered_mul (i j : ℕ) (b g : B) :
    (mulOperator b * Q i) * (mulOperator g * Q j) =
      ∑ p ∈ antidiagonal i,
        mulOperator (b * (Q p.2).val g) * ((p.1+j).choose j • Q (p.1+j)) := by
  rw [mul_assoc,← mul_assoc (Q i),commute,sum_mul,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [mul_assoc _ (Q p.1),Q_mul,← mul_assoc]
  simp only [mulOperator,map_mul]

/-- Action on the framed polynomial line with potential a dx. -/
def act (a : B) : Ops →ₐ[ℚ] Module.End ℚ B := (rep a).comp present.symm.toAlgHom

theorem act_present (a : B) (w : Weyl ℚ) : act a (present w) = rep a w := by
  simp [act]

theorem act_mul (a g f : B) : act a (mulOperator g) f = g*f := by
  rw [mulOperator,act_present,coeff_apply]

theorem act_first (a : B) : act a (Q 1) = op a := by rw [Q_one,act_present,rep_D]

theorem act_unique (a : B) (ρ : Ops →ₐ[ℚ] Module.End ℚ B)
    (hX : ρ (mulOperator x) = Action.mult x) (hD : ρ (Q 1) = op a) :
    ρ = act a := by
  rw [mulOperator,coeff_x] at hX
  rw [Q_one] at hD
  have h : ρ.comp present.toAlgHom = rep a :=
    GLCPolynomialWeyl.hom_ext ℚ (hX.trans (rep_X a).symm) (hD.trans (rep_D a).symm)
  apply AlgHom.ext
  intro P
  obtain ⟨w,rfl⟩ := present.surjective P
  rw [act_present]
  exact DFunLike.congr_fun h w

theorem actionMap_apply (a f : B) (i : ℕ) :
    act a (Q i) f = (i.factorial : ℚ)⁻¹ • ((op a)^i) f := by
  rw [Q,act_present]
  exact value_pow a f i

theorem section_read (a f : B) (n : ℕ) (i : Fin (n+1)) :
    act a (Q i.val) f = readAt n i (LocalChart.right ℚ B n f *
      OneVariable.transport ℚ B (potential a) n () ()) := by
  rw [Q,act_present,read_action]

end
end GLCJet.PolynomialLine.Action.Laws
