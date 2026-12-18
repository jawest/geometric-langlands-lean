import GLCSpectralTelTensor

/-! # The signed telescope resolves Laurent base change -/

open CategoryTheory
open scoped Polynomial TensorProduct
open LaurentPolynomial
namespace GLCSpectral.Koszul.Telescope
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {i : ℤ}

open TensorProduct Finsupp
variable [Module k[X] V] [IsScalarTower k k[X] V]
  (C : Data k V) (h : ∀ (p : k[X]) x, action C p x = p • x)

def deltaB : Module.End k[X] V where
  toFun := C.δ
  map_add' := map_add _
  map_smul' p x := by
    change C.δ (p • x) = p • C.δ x
    rw [← h,← h,differential_linear]

def deltaL : Module.End (LP k) (Change k V) :=
  AlgebraTensorModule.lTensor (LP k) (LP k) (deltaB C h)

theorem eval_d (x : Stages V) : evaluate k V (each C.δ x) = deltaL C h (evaluate k V x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | single n v =>
    rw [each_single,eval_single,eval_single,deltaL,AlgebraTensorModule.lTensor_tmul]
    rfl

include h in
theorem eval_T (x : Stages V) : evaluate k V (each C.T x) = (T 1 : LP k) • evaluate k V x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,smul_add]
  | single n v =>
    rw [each_single,eval_single,eval_single,period_act C h,← smul_tmul,Algebra.smul_def,
      algebraMap_eq_toLaurent,Polynomial.toLaurent_X,smul_tmul',smul_eq_mul]

/-- Homogeneous tensors are finite sums of t⁻ⁿ ⊗ v with v in degree j+2n. -/
def localized : Data k (Change k V) where
  gr j := (pieces C j).map (evaluate k V)
  δ := (deltaL C h).restrictScalars k
  T := ((T 1 : LP k) • (LinearMap.id : Module.End (LP k) (Change k V))).restrictScalars k
  up := by
    rintro j _ ⟨x,hx,rfl⟩
    exact ⟨each C.δ x,(stages C).up _ _ hx,eval_d C h x⟩
  two := by
    rintro j _ ⟨x,hx,rfl⟩
    exact ⟨each C.T x,(stages C).two _ _ hx,eval_T C h x⟩
  sq y := by
    obtain ⟨x,rfl⟩ := eval_surjective k V y
    change deltaL C h (deltaL C h (evaluate k V x)) = 0
    have e : each C.δ (each C.δ x) = 0 := (stages C).sq _
    rw [← eval_d,← eval_d,e,map_zero]
  commute x := map_smul (deltaL C h) (T 1) x

def stageMap : Morph (stages C) (localized C h) where
  f := evaluate k V
  degree _ x hx := ⟨x,hx,rfl⟩
  chain := eval_d C h
  linear := eval_T C h

def comparison : Morph (tel C) (localized C h) :=
  projection (stageMap C h) (eval_gap C h)

theorem comparison_qis : QuasiIso (induced (comparison C h)) :=
  projection_qis (stageMap C h) (eval_gap C h) (fun _ _ hy => hy) (eval_exact C h)

theorem comparison_start (v : V) :
    (comparison C h).f ((start C).f v) = (1 : LP k) ⊗ₜ[k[X]] v := by
  change evaluate k V (single 0 v) = _
  rw [eval_single,Nat.cast_zero,neg_zero,T_zero]

end
end GLCSpectral.Koszul.Telescope
