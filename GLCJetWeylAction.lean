import GLCPolynomialWeyl
import GLCJetPolynomialLineRead

/-! A left action of the presented rational Weyl algebra on a regular
polynomial line with potential a(x) dx. -/
namespace GLCJet.PolynomialLine.Action
open GLCPolynomialWeyl OneVariable Finset
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 800
attribute [local instance] instFormallyEtaleB

def mult : B →ₐ[ℚ] Module.End ℚ B := Algebra.lsmul ℚ ℚ B
def op (a : B) : Module.End ℚ B := (MvPolynomial.pderiv 0).toLinearMap + mult a

theorem op_apply (a f : B) : op a f = MvPolynomial.pderiv 0 f + a*f := rfl

theorem rule (a f g : B) :
    op a (f*g) = op a f * g + f * MvPolynomial.pderiv 0 g := by
  rw [op_apply,op_apply,MvPolynomial.pderiv_mul]
  ring

theorem relation (a : B) : op a * mult x - mult x * op a = 1 := by
  apply LinearMap.ext
  intro f
  change op a (x*f) - x * op a f = f
  rw [mul_comm x f,rule,show MvPolynomial.pderiv 0 x = 1 from MvPolynomial.pderiv_X_self 0]
  ring

def rep (a : B) : Weyl ℚ →ₐ[ℚ] Module.End ℚ B := lift ℚ (mult x) (op a) (relation a)
def module (a : B) : Module (Weyl ℚ) B := Module.compHom B (rep a).toRingHom

theorem rep_X (a : B) : rep a (X ℚ) = mult x := lift_X ℚ _ _ _
theorem rep_D (a : B) : rep a (D ℚ) = op a := lift_D ℚ _ _ _

theorem generator (a f : B) :
    letI := module a
    D ℚ • f = MvPolynomial.pderiv 0 f + a*f := by
  change rep a (D ℚ) f = _
  rw [rep_D,op_apply]

/-- The one-variable coefficient subalgebra acts by the given B-action. -/
def includeB : B →ₐ[ℚ] Weyl ℚ :=
  (polynomial ℚ).comp (MvPolynomial.aeval (fun _ => Polynomial.X))

theorem rep_include (a : B) : (rep a).comp includeB = mult := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [Subsingleton.elim i 0,AlgHom.comp_apply,includeB,AlgHom.comp_apply,
    MvPolynomial.aeval_X,polynomial,Polynomial.aeval_X,rep_X]
  rfl

theorem multiplication (a g f : B) :
    letI := module a
    includeB g • f = g*f := by
  change ((rep a).comp includeB) g f = _
  rw [rep_include]
  rfl

/-- The previously checked Kähler-valued connection d + x dx induces
the same first-order generator on every section. -/
theorem form_action (f : B) :
    (KaehlerDifferential.mvPolynomialBasis ℚ (Fin 1)).repr
      (TensorProduct.rid B _ (line f)) 0 = rep x (D ℚ) f := by
  rw [rep_D,op_apply]
  change (KaehlerDifferential.mvPolynomialBasis ℚ (Fin 1)).repr
    (TensorProduct.rid B _ (TensorProduct.tmul B (KaehlerDifferential.D ℚ B f) (1:B) +
      TensorProduct.tmul B form f)) 0 = _
  simp [form,x,mul_comm]

theorem direction_eq : direction ℚ B = MvPolynomial.pderiv 0 := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [Subsingleton.elim i 0,MvPolynomial.pderiv_X_self]
  exact direction_coord ℚ B

/-- Divided powers are elements of the actual Weyl quotient. -/
def divided (n : ℕ) : Weyl ℚ := (n.factorial : ℚ)⁻¹ • (D ℚ)^n

def value (a f : B) (n : ℕ) := rep a (divided n) f

theorem value_pow (a f : B) (n : ℕ) :
    value a f n = (n.factorial : ℚ)⁻¹ • ((op a)^n) f := by
  rw [value,divided,map_smul,map_pow,rep_D]
  rfl

theorem value_zero (a f : B) : value a f 0 = f := by
  simp [value_pow]

theorem value_step (a f : B) (n : ℕ) :
    op a (value a f n) = (n+1) • value a f (n+1) := by
  rw [value_pow,value_pow,map_smul,pow_succ',Module.End.mul_apply,
    ← Nat.cast_smul_eq_nsmul ℚ,smul_smul,Nat.factorial_succ,Nat.cast_mul]
  have hn : ((n+1:ℕ):ℚ) ≠ 0 := by positivity
  rw [mul_inv_rev,mul_left_comm, mul_inv_cancel₀ hn,mul_one]

theorem value_product (a f : B) (n : ℕ) :
    (∑ p ∈ antidiagonal n, value a 1 p.1 * coeff (direction ℚ B) p.2 f) = value a f n := by
  refine Translation.convolution (op a).toAddMonoidHom
    (fun i j => value a 1 i * coeff (direction ℚ B) j f)
    (value a f) ?_ ?_ (value_step a f) n
  · intro i j
    change op a _ = _
    rw [rule,← direction_eq,value_step,coeff_step,smul_mul_assoc,mul_smul_comm]
  · change value a f 0 = value a 1 0 * coeff (direction ℚ B) 0 f
    rw [value_zero,value_zero,one_mul]
    rfl
end
end GLCJet.PolynomialLine.Action
