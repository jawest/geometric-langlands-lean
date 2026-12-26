import GLCJetSymScalar
import Mathlib.RingTheory.Kaehler.Polynomial

/-! The scalar comparison uses only the two endpoint actions and the value
on one. All constructions in this file are local to Lean 4.19. -/
open TensorProduct KaehlerDifferential CategoryTheory
namespace GLCJet.Tower.ScalarCheck
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 580000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 250
open LocalChart Glue
attribute [local instance] Glue.pullModule

section
variable {R J : Type} [CommRing R] [CommRing J] {p q : R →+* J}

/-- For the identity map on the coefficient ring J, the semilinear
transport specializes to a J-linear map. No invertibility is required. -/
theorem determined (T : Pull p R →ₗ[J] Pull q R)
    (h : T (gen p (1:R)) = gen q (1:R)) :
    T = (Sym.scalar p q).toLinearMap := by
  apply LinearMap.ext
  intro z
  induction z using generate p with
  | hz => simp
  | ha _ _ a b => rw [map_add,map_add,a,b]
  | hs _ _ a => rw [map_smul,map_smul,a]
  | hg a =>
    have e : gen p a = p a • gen p (1:R) := by
      rw [← Reverse.gen_scalar,smul_eq_mul,mul_one]
    rw [e,map_smul,map_smul,h,LinearEquiv.coe_coe,Sym.scalar_gen]

theorem functions (r : R) :
    Sym.scalar p q (gen p r) = p r • gen q (1:R) := by
  have e : gen p r = p r • gen p (1:R) := by
    rw [← Reverse.gen_scalar,smul_eq_mul,mul_one]
  rw [e,map_smul,Sym.scalar_gen]

theorem target_eval (r : R) :
    Sym.eval q (Sym.scalar p q (gen p r)) = p r := by
  rw [functions,map_smul,Sym.eval_one,smul_eq_mul,mul_one]
end

variable (k R : Type) [CommRing k] [CommRing R] [Algebra k R]

/-- Evaluate in the target (first) scalar frame. -/
def output (n : ℕ) (r : R) : Jets k R n :=
  Sym.eval (left k R n).toRingHom
    ((Sym.canonical k R).iso n (gen (right k R n).toRingHom r))

theorem output_eq (n : ℕ) (r : R) : output k R n r = right k R n r := by
  exact target_eval (p := (right k R n).toRingHom) (q := (left k R n).toRingHom) r

/-- On the fixed atlas this is precisely the categorical unit, including
on arbitrary sections. The one-variable test below requires no atlas. -/
theorem unit_output {s : Set R} {A : s → Type} [∀ i, CommRing (A i)]
    [∀ i, Algebra k (A i)] [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)]
    [∀ i, Algebra ℚ (A i)] (U : Cat.Atlas k R s A) (n : ℕ) (r : R) :
    Sym.eval (left k R n).toRingHom
      ((MonoidalCategoryStruct.tensorUnit (Cat.JetsObj U)).system.iso n
        (gen (right k R n).toRingHom r)) = right k R n r := by
  rw [Sym.scalar_system]
  exact output_eq k R n r

theorem right_coeff (r : R) : Reverse.coeff k R (right k R 1 r) = D k R r := by
  apply Reverse.inc_inj
  rw [Reverse.inc_coeff,aug_right]
  exact Diagonal.right_sub_left k R r

theorem recover_scalar :
    Reverse.recover k R ((Sym.canonical k R).iso 1) = Sym.scalarOp k R := by
  apply AddMonoidHom.ext
  intro r
  change Reverse.peel k R R (Sym.scalar (right k R 1).toRingHom (left k R 1).toRingHom
    (gen _ r)) = D k R r ⊗ₜ[R] (1:R)
  rw [functions,Reverse.peel_pure]
  exact congrArg (fun w : Ω[R⁄k] => w ⊗ₜ[R] (1:R)) (right_coeff k R r)

section Polynomial
open MvPolynomial
local notation "B" => MvPolynomial Unit k
local notation "L" => left k B 1
local notation "P" => right k B 1
local notation "e" => (P (X ()) - L (X ()))
local notation "inc" => Diagonal.cotangentInclusion k B

/-- Uniqueness of the actual coordinates 1,e in the first quotient. -/
theorem expansion_iff (f a b : B) :
    output k B 1 f = L a + L b * e ↔ a = f ∧ b = pderiv () f := by
  rw [output_eq]
  have h : e = inc (D k B (X ())) := Diagonal.right_sub_left k B _
  rw [h]
  have mul : L b * inc (D k B (X ())) = inc (b • D k B (X ())) :=
    (Diagonal.cotangent_left k B _ _).symm
  rw [mul]
  have he : P f - L f = inc (D k B f) := Diagonal.right_sub_left k B _
  have hd : b • D k B (X ()) = D k B f ↔ b = pderiv () f := by
    rw [← (mvPolynomialBasis k Unit).repr.injective.eq_iff]
    constructor
    · intro H
      simpa using congrArg (fun g : Unit →₀ B => g ()) H
    · intro H
      ext i
      cases i
      simp [H]
  constructor
  · intro H
    have ha := congrArg (aug k B 1) H
    have hz : aug k B 1 (inc (b • D k B (X ()))) = 0 := Diagonal.cotangent_aug k B _
    rw [aug_right,map_add,aug_left,hz,add_zero] at ha
    subst a
    refine ⟨rfl,hd.mp (Reverse.inc_inj k B ?_)⟩
    rw [← he,H,add_sub_cancel_left]
  · rintro ⟨rfl,hb⟩
    rw [hd.mpr hb]
    exact sub_eq_iff_eq_add'.mp he

/-- Specialize any linear transport with the functions-unit equation
to the two coordinate operators at order one. -/
theorem normalized_coordinates
    (T : Pull (P).toRingHom B →ₗ[Jets k B 1] Pull (L).toRingHom B)
    (h : T (gen (P).toRingHom (1:B)) = gen (L).toRingHom (1:B))
    (f a b : B) :
    Sym.eval (L).toRingHom (T (gen (P).toRingHom f)) = L a + L b * e ↔
      a = f ∧ b = pderiv () f := by
  rw [determined T h]
  exact expansion_iff k f a b
end Polynomial

open MvPolynomial
local notation "Q" => MvPolynomial Unit ℚ
local notation "x" => (X () : Q)

/-- The actual linear coefficient, evaluated at the rational point X = 2. -/
def slope (z : Jets ℚ Q 1) : ℚ :=
  MvPolynomial.eval (fun _ => (2:ℚ)) ((mvPolynomialBasis ℚ Unit).repr (Reverse.coeff ℚ Q z) ())

theorem signed_control :
    let f := x^3 - x
    let z := output ℚ Q 1 f
    let base := left ℚ Q 1 f
    MvPolynomial.eval (fun _ => (2:ℚ)) (aug ℚ Q 1 z) = 6 ∧
      slope z = 11 ∧ slope base = 0 ∧ slope (base - z) = -11 := by
  dsimp only
  rw [output_eq,aug_right]
  have hz : Reverse.coeff ℚ Q (left ℚ Q 1 (x^3-x)) = 0 := by
    apply Reverse.inc_inj
    rw [Reverse.inc_coeff,aug_left,map_zero]
    exact sub_self _
  unfold slope
  rw [map_sub (Reverse.coeff ℚ Q),right_coeff,hz]
  simp only [map_zero,zero_sub,map_neg,Finsupp.neg_apply,mvPolynomialBasis_repr_apply]
  norm_num [pderiv_pow]

end
end GLCJet.Tower.ScalarCheck
