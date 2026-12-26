import GLCJetWeylBridge
namespace GLCJet.PolynomialLine.Action.Laws
open GLCPolynomialWeyl Finset
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 1400
attribute [local instance] instFormallyEtaleB

def lineModule (a : B) : Module Ops B := Module.compHom B (act a).toRingHom

theorem scalars (a g f : B) :
    letI : SMul Ops B := (lineModule a).toSMul
    mulOperator g • f = g • f := by
  change act a (mulOperator g) f = g * f
  exact act_mul a g f

variable {M : Type*} [AddCommGroup M] [Module B M] [Module Ops M]
  (e : B ≃ₗ[B] M) (hM : ∀ (g : B) (m : M), mulOperator g • m = g • m)
  (a : B) (hD : ∀ f : B, Q 1 • e f = e (op a f))

include hM hD in
theorem framed_action (P : Ops) (f : B) : P • e f = e (act a P f) := by
  have h (g f : B) : mulOperator g • e f = e (act a (mulOperator g) f) := by
    rw [act_mul,hM,← map_smul]
    rfl
  obtain ⟨w,rfl⟩ := present.surjective P
  revert f
  refine GLCPolynomialWeyl.induction ℚ
    (fun w => ∀ f : B, present w • e f = e (act a (present w) f)) ?_ ?_ ?_ ?_ ?_ w
  · intro c
    rw [← includeB.commutes c]
    exact h _
  · rw [← coeff_x]
    exact h _
  · intro f
    rw [← Q_one,act_first]
    exact hD f
  · intro u v hu hv f
    rw [map_mul,mul_smul,hv,hu,map_mul,Module.End.mul_apply]
  · intro u v hu hv f
    rw [map_add,add_smul,hv,hu,map_add,LinearMap.add_apply,map_add]

include hM hD in
theorem orbit (f : B) (n : ℕ) (i : Fin (n+1)) :
    Q i.val • e f = e (readAt n i (LocalChart.right ℚ B n f *
        OneVariable.transport ℚ B (potential a) n () ())) := by
  rw [framed_action e hM a hD,section_read a f n i]

/-- Both coefficients are read in the same third-order endpoint quotient. -/
theorem cubic_test :
    let s := LocalChart.right ℚ B 3 x * OneVariable.transport ℚ B (potential x) 3 () ()
    atTwo (readAt 3 2 s) = 7 ∧ atTwo (readAt 3 3 s) = 43/6 ∧
      atTwo (((op x)^3) x) = 43 ∧ atTwo (readAt 3 3 s) ≠ atTwo (((op x)^3) x) := by
  dsimp only
  rw [← section_read,← section_read,actionMap_apply,actionMap_apply]
  rw [show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl]
  norm_num [Nat.factorial,pow_succ,Module.End.mul_apply,op_apply,x,MvPolynomial.pderiv_mul,
    atTwo,Algebra.smul_def,MvPolynomial.algebraMap_eq]

/-- Inner multiplication by x contributes one extra term at order two. -/
theorem order_test :
    atTwo (act x (Q 2 * mulOperator x) x) = 19 ∧
    atTwo (act x (mulOperator x * Q 2) x) = 14 := by
  rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,act_mul,act_mul,
    actionMap_apply,actionMap_apply]
  norm_num [Nat.factorial,pow_succ,Module.End.mul_apply,op_apply,x,MvPolynomial.pderiv_mul,
    atTwo,Algebra.smul_def,MvPolynomial.algebraMap_eq]
end
end GLCJet.PolynomialLine.Action.Laws
