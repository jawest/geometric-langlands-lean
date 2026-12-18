import GLCSpectralGammaUnit
import GLCSpectralGammaSquare

/-! # The three squares of the strict localization triangle -/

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
variable [Module k[X] W] [IsScalarTower k k[X] W]
  (B : Data k W) (b : ∀ (p : k[X]) x, action B p x = p • x) (f : Morph C B)

def polynomialMap : V →ₗ[k[X]] W where
  toFun := f.f
  map_add' := map_add _
  map_smul' p x := by
    change f.f (p • x) = p • f.f x
    rw [← h,← b,polynomial_linear]

def baseMap : Change k V →ₗ[LP k] Change k W :=
  AlgebraTensorModule.lTensor (LP k) (LP k) (polynomialMap C h B b f)

omit [IsScalarTower k k[X] V] [IsScalarTower k k[X] W] in
theorem base_tmul (a : LP k) (x : V) :
    baseMap C h B b f (a ⊗ₜ[k[X]] x) = a ⊗ₜ[k[X]] f.f x := by
  rw [baseMap,AlgebraTensorModule.lTensor_tmul]; rfl

theorem base_eval (x : Stages V) :
    baseMap C h B b f (evaluate k V x) =
      evaluate k W (mapRange.linearMap f.f x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | single n v =>
    have e : mapRange.linearMap f.f (single n v) = single n (f.f v) :=
      mapRange_single (hf := map_zero f.f)
    rw [e,eval_single,eval_single,base_tmul]

def localMap : Morph (localized C h) (localized B b) where
  f := (baseMap C h B b f).restrictScalars k
  degree := by
    rintro j _ ⟨z,hz,rfl⟩
    exact ⟨mapRange.linearMap f.f z,fun n => f.degree _ _ (hz n),(base_eval C h B b f z).symm⟩
  chain x := by
    change baseMap C h B b f (deltaL C h x) = deltaL B b (baseMap C h B b f x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | tmul a x =>
      rw [base_tmul,deltaL,deltaL,AlgebraTensorModule.lTensor_tmul,
        AlgebraTensorModule.lTensor_tmul,base_tmul]
      exact congrArg (fun y : W => a ⊗ₜ[k[X]] y) (f.chain x)
  linear x := map_smul (baseMap C h B b f) (T 1) x

theorem unit_natural (x : V) :
    (localMap C h B b f).f ((unitMap C h).f x) = (unitMap B b).f (f.f x) := by
  rw [unit_apply,unit_apply]; exact base_tmul C h B b f _ _

def gammaMap : Morph (gamma C h) (gamma B b) :=
  mapFiber (unitMap C h) (unitMap B b) f (localMap C h B b f) (unit_natural C h B b f)

theorem triangle_natural :
    thenMap (enterFiber (unitMap C h)) (gammaMap C h B b f) =
      thenMap (downMap (localMap C h B b f)) (enterFiber (unitMap B b)) ∧
    thenMap (gammaMap C h B b f) (forgetFiber (unitMap B b)) =
      thenMap (forgetFiber (unitMap C h)) f ∧
    thenMap f (unitMap B b) = thenMap (unitMap C h) (localMap C h B b f) :=
  ⟨enter_natural _ _ _ _ _,forget_natural _ _ _ _ _,morph_ext (fun x =>
    (unit_natural C h B b f x).symm)⟩

end
end GLCSpectral.Koszul.Telescope
