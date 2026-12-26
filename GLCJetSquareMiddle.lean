import GLCJetSquareTest
import GLCJetTaylorBoxIdeal

/-!
# The moving square-root midpoint

Read a triple of actual Laurent jets by fixing u₀ = 2 and prescribing only
x₁ = 4+s and x₂ = 4+s+t in the square-zero rectangle. The inverse étale
coordinate map supplies the other two Laurent points. No mixed coefficient
is specified in the input.
-/

open TensorProduct TrivSqZeroExt
namespace GLCJet.SquareChart.Middle
noncomputable section
open SecondDiagonal EtaleTensor TaylorSquare
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

local instance : Algebra P B := chart.toAlgebra
local instance : IsScalarTower ℚ P B := tower
local instance : Algebra.FormallyEtale P B := formallyEtale

local notation "Rect" => Box ℚ
local notation "s" => Xstep ℚ
local notation "t" => Ystep ℚ
local notation "res" => boxResidue ℚ ℚ
local notation "Mix" => B ⊗[ℚ] (P ⊗[ℚ] P)

local instance : CommRing (P ⊗[ℚ] P) := inferInstance
local instance : CommRing Mix := inferInstance
local instance : CommRing (Three ℚ B) := inferInstance
local instance : CommRing (TripleParts ℚ B) := inferInstance

def center : B →ₐ[ℚ] ℚ :=
  { atTwo with commutes' := RingHom.congr_fun (RingHom.ext_rat (atTwo.comp (algebraMap ℚ B)) (algebraMap ℚ ℚ)) }

def c : ℚ →ₐ[ℚ] Rect := (inlAlgHom ℚ (Dual ℚ) (Dual ℚ)).comp (inlAlgHom ℚ ℚ ℚ)
def shift (d : Rect) : P →ₐ[ℚ] Rect := MvPolynomial.aeval (fun _ => c 4 + d)

theorem residue_shift (d : Rect) (h : res d = 0) : (res).comp (shift d) = center.comp chart := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,AlgHom.comp_apply,shift,MvPolynomial.aeval_X,map_add,h,add_zero,
    chart,MvPolynomial.aeval_X,map_pow]
  change (4:ℚ) = atTwo u ^ 2
  rw [atTwo_u]
  norm_num

def raw : Mix →ₐ[ℚ] Rect :=
  Algebra.TensorProduct.lift (R := ℚ) (S := ℚ) (A := B) (B := P ⊗[ℚ] P) (C := Rect)
    (c.comp center) (twoMap ℚ P (B := Rect) (shift s) (shift (s+t)))
    (fun a b => Commute.all ((c.comp center) a) (twoMap ℚ P (B := Rect) (shift s) (shift (s+t)) b))

theorem raw_tmul (a : B) (b d : P) :
    raw (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] d)) = c (center a) * (shift s b * shift (s+t) d) := by
  rw [raw,Algebra.TensorProduct.lift_tmul,twoMap_tmul,AlgHom.comp_apply]

theorem raw_center : (res).comp raw =
    center.comp ((collapse ℚ B).comp (replaceAwayFromLeft ℚ P B)) := by
  have hs : res s = 0 := rfl
  have ht : res t = 0 := rfl
  apply Algebra.TensorProduct.ext'
  intro a bc
  induction bc using TensorProduct.induction_on with
  | zero => simp
  | add l r hl hr => simpa only [tmul_add,map_add] using congrArg₂ (· + ·) hl hr
  | tmul b d =>
    simp only [AlgHom.comp_apply,raw_tmul,replaceAwayFromLeft_tmul,collapse_tmul,map_mul]
    rw [← AlgHom.comp_apply (boxResidue ℚ ℚ) (shift s),residue_shift s hs,
      ← AlgHom.comp_apply (boxResidue ℚ ℚ) (shift (s+t)),residue_shift _ (by rw [map_add,hs,ht,add_zero])]
    rfl

private theorem kill {A D E T : Type} [CommRing A] [CommRing D] [CommRing E] [CommRing T]
    [Algebra ℚ A] [Algebra ℚ D] [Algebra ℚ E]
    [Algebra ℚ T] (f : A →ₐ[ℚ] T) (r : T →ₐ[ℚ] ℚ)
    (q : A →ₐ[ℚ] D) (l : D →ₐ[ℚ] E) (a : E →ₐ[ℚ] ℚ)
    (comm : r.comp f = a.comp (l.comp q)) (hn : ∀ v w m : T, r v = 0 → r w = 0 → r m = 0 → v*w*m = 0)
    (z : A) (hz : z ∈ ((RingHom.ker l.toRingHom).comap q.toRingHom) ^ 3) : f z = 0 := by
  let I := (RingHom.ker l.toRingHom).comap q.toRingHom
  have h (v : A) (hv : v ∈ I) : r (f v) = 0 := by
    change l (q v) = 0 at hv
    rw [← AlgHom.comp_apply,comm,AlgHom.comp_apply,AlgHom.comp_apply,hv,map_zero]
  have le : I ^ 3 ≤ RingHom.ker f.toRingHom := by
    rw [show I ^ 3 = (I * I) * I by rw [pow_succ (n := 2),pow_two]]
    apply Submodule.mul_le.mpr
    intro ab hab m hm
    refine Submodule.mul_induction_on (M := I) (N := I)
      (C := fun v => f (v*m) = 0) hab ?_ ?_
    · intro v hv w hw
      rw [map_mul,map_mul]
      exact hn _ _ _ (h v hv) (h w hw) (h m hm)
    · intro v w hv hw
      rw [add_mul,map_add,hv,hw,zero_add]
  exact le hz

section
variable (A D T : Type) [CommRing T] [Algebra ℚ T] [CommRing A] [CommRing D] [Algebra ℚ A] [Algebra ℚ D]
  [Algebra A D] [IsScalarTower ℚ A D] [Algebra.FormallyEtale A D]
  (r : T →ₐ[ℚ] ℚ) (hn : ∀ v w m : T, r v = 0 → r w = 0 → r m = 0 → v*w*m = 0)
  (f : D ⊗[ℚ] (A ⊗[ℚ] A) →ₐ[ℚ] T) (a : D →ₐ[ℚ] ℚ)
  (comm : r.comp f = a.comp ((collapse ℚ D).comp (replaceAwayFromLeft ℚ A D)))

private def descend : TripleParts ℚ D →+* T :=
  (Ideal.Quotient.lift (tripleLeftMixedIdeal ℚ A D ^ 3) f.toRingHom
    (kill f r (replaceAwayFromLeft ℚ A D) (collapse ℚ D) a comm hn)).comp (leftTripleJetRingEquiv ℚ A D 2).symm.toRingHom

private theorem descend_apply (b : D) (d e : A) :
    descend A D T r hn f a comm (tripleQuotient ℚ D
      (b ⊗ₜ[ℚ] (algebraMap A D d ⊗ₜ[ℚ] algebraMap A D e))) =
    f (b ⊗ₜ[ℚ] (d ⊗ₜ[ℚ] e)) := by
  have h : leftTripleJetRingEquiv ℚ A D 2 (Ideal.Quotient.mk _ (b ⊗ₜ[ℚ] (d ⊗ₜ[ℚ] e))) =
      tripleQuotient ℚ D (b ⊗ₜ[ℚ] (algebraMap A D d ⊗ₜ[ℚ] algebraMap A D e)) := by
    change tripleQuotient ℚ D (replaceAwayFromLeft ℚ A D (b ⊗ₜ[ℚ] (d ⊗ₜ[ℚ] e))) = _
    rw [replaceAwayFromLeft_tmul]
  rw [← h,descend,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply]
  rfl
private def lifted : {F : TripleParts ℚ D →+* T // ∀ b : D, ∀ d e : A,
    F (tripleQuotient ℚ D (b ⊗ₜ[ℚ] (algebraMap A D d ⊗ₜ[ℚ] algebraMap A D e))) =
      f (b ⊗ₜ[ℚ] (d ⊗ₜ[ℚ] e))} :=
  ⟨descend A D T r hn f a comm,descend_apply A D T r hn f a comm⟩
end

private theorem box_zero (a b d : Rect) (ha : res a = 0) (hb : res b = 0)
    (hd : res d = 0) : a*b*d = 0 := by
  obtain ⟨a₁,a₂,rfl⟩ := nil_decompose ℚ ℚ a ha
  obtain ⟨b₁,b₂,rfl⟩ := nil_decompose ℚ ℚ b hb
  obtain ⟨d₁,d₂,rfl⟩ := nil_decompose ℚ ℚ d hd
  exact triple_zero ℚ a₁ a₂ b₁ b₂ d₁ d₂

private def probe := lifted P B Rect (boxResidue ℚ ℚ) box_zero raw center raw_center
def test : TripleParts ℚ B →+* Rect := probe.val

set_option maxHeartbeats 1150000 in
theorem test_raw (a : B) (b d : P) :
    test (tripleQuotient ℚ B
      (a ⊗ₜ[ℚ] (algebraMap P B b ⊗ₜ[ℚ] algebraMap P B d))) =
    raw (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] d)) :=
  probe.property a b d

theorem test_mixed (a : B) (b d : P) :
    test (tripleQuotient ℚ B (a ⊗ₜ[ℚ] (chart b ⊗ₜ[ℚ] chart d))) =
    c (center a) * (shift s b * shift (s+t) d) :=
  by
    have h := test_raw a b d
    rw [raw_tmul] at h
    exact h

/-- Actual point maps to the order-two total diagonal quotient. -/
def p (i : Fin 3) : B →ₐ[ℚ] TripleParts ℚ B :=
  (TripleChart.q ℚ B 2).comp (TripleChart.pointAt ℚ B i)

theorem initial (b : B) : test (p 0 b) = c (atTwo b) := by
  have h := test_mixed b 1 1
  simp only [map_one,mul_one] at h
  exact h

theorem coordinate_inputs :
    test (p 0 (chart x)) = c 4 ∧ test (p 1 (chart x)) = c 4 + s ∧
    test (p 2 (chart x)) = c 4 + (s+t) := by
  refine ⟨?_,?_,?_⟩
  · rw [initial,chart_x,map_pow,atTwo_u]
    norm_num
  · have h := test_mixed 1 x 1
    simp only [map_one,one_mul,mul_one,shift,x,MvPolynomial.aeval_X] at h
    exact h
  · have h := test_mixed 1 1 x
    simp only [map_one,one_mul,mul_one,shift,x,MvPolynomial.aeval_X] at h
    exact h

/-- Evaluate the already proved pair expansion on the edge from 0 to i. -/
theorem value (i : Fin 3) (d : Rect) (h : test (p i (chart x)) = c 4 + d) :
    test (p i u) = c 2 + c (1/4) * d - c (1/4)^3 * d^2 := by
  let e := TripleChart.edgeJet ℚ B 2 0 i
  have l (a : B) : e (left a) = p 0 a := TripleChart.edgeJet_left ℚ B 2 0 i a
  have r (a : B) : e (right a) = p i a := TripleChart.edgeJet_right ℚ B 2 0 i a
  have hd : test (e dx) = d := by
    rw [dx,map_sub,r,l,map_sub,h,coordinate_inputs.1,add_sub_cancel_left]
  rw [← r,endpoint,map_sub,map_add,map_mul,map_mul,map_pow,map_pow,l,l,
    map_sub,map_add,map_mul,map_mul,map_pow,map_pow,hd,initial,initial,atTwo_u,atTwo_w]

def step : TripleParts ℚ B := p 2 (chart x) - p 1 (chart x)

def actual : TripleParts ℚ B := p 2 u - p 1 u

/-- Retain the same second x-step and both Taylor terms, but freeze
the Jacobian at the initial point. -/
def frozen : TripleParts ℚ B := p 0 w * step - p 0 w ^ 3 * step ^ 2

/-- On edge 12 of the Laurent triple the Jacobian is evaluated at point 1. -/
theorem recentered : actual = p 1 w * step - p 1 w ^ 3 * step ^ 2 := by
  let e := TripleChart.edgeJet ℚ B 2 1 2
  have l (a : B) : e (left a) = p 1 a := TripleChart.edgeJet_left ℚ B 2 1 2 a
  have r (a : B) : e (right a) = p 2 a := TripleChart.edgeJet_right ℚ B 2 1 2 a
  have hd : e dx = step := by rw [dx,map_sub,r,l,step]
  have h := congrArg e endpoint
  rw [map_sub,map_add,map_mul,map_mul,map_pow,map_pow,l,l,r,hd] at h
  rw [actual,h,add_sub_assoc,add_sub_cancel_left]

theorem step_read : test step = t := by
  rw [step,map_sub,coordinate_inputs.2.2,coordinate_inputs.2.1]
  ring

theorem moving : test actual = ⟨0,⟨1/4,-1/32⟩⟩ := by
  rw [actual,map_sub,value 2 _ coordinate_inputs.2.2,value 1 _ coordinate_inputs.2.1]
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    norm_num [c, Xstep, Ystep, fst_mul, snd_mul, op_smul_eq_smul, smul_eq_mul, pow_two]

theorem stationary : test frozen = ⟨0,⟨1/4,0⟩⟩ := by
  rw [frozen,map_sub,map_mul,map_mul,map_pow,map_pow,initial,atTwo_w,step_read]
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    norm_num [c, Ystep, fst_mul, snd_mul, op_smul_eq_smul, smul_eq_mul, pow_two]

theorem mixed_contrast :
    (test actual).snd.snd = -1/32 ∧ (test frozen).snd.snd = 0 ∧ actual ≠ frozen := by
  rw [moving,stationary]
  refine ⟨rfl,rfl,?_⟩
  intro h
  have e := congrArg (fun z => (test z).snd.snd) h
  simp only [moving,stationary] at e
  norm_num at e

end
end GLCJet.SquareChart.Middle
