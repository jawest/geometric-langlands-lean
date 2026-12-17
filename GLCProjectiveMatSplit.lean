import GLCProjectiveMatProduct

/-! Evaluation at the chart origin splits by constant matrices. Its strict kernel on the small model consists exactly of residue matrices. -/

namespace GLC1.ProjectiveLine.MatCup
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

open TwoChart Forms Cech DeRham Sections
variable (k : Type u) [Field k]
local notation "H" => TrivSqZeroExt k k
local notation "C" => Cup.Cochains k

def constant : Mat k →+* Modes k := (TrivSqZeroExt.inlHom k k).mapMatrix

def origin : Modes k →ₗ[k] Mat k := (TrivSqZeroExt.fstHom k k k).toLinearMap.mapMatrix

def pole : Mat k →ₗ[k] Modes k := (TrivSqZeroExt.inrHom k k).mapMatrix

def residue : Modes k →ₗ[k] Mat k := (TrivSqZeroExt.sndHom k k).mapMatrix

def evaluate : Cochains k →ₗ[k] Mat k := (origin k).comp (coeff k)

def sectionMap : Mat k →ₗ[k] Cochains k :=
  (includeModes k).comp (Algebra.linearMap k H).mapMatrix

theorem section_apply (a : Mat k) : sectionMap k a = includeModes k (constant k a) := rfl

theorem eval_entry (x : Cochains k) (i j : Fin 2) :
    evaluate k x i j = Rigid.atZero k (x i j).1 := rfl

theorem origin_mul (a b : Modes k) : origin k (a*b) = origin k a * origin k b :=
  map_mul ((TrivSqZeroExt.fstHom k k k).toRingHom.mapMatrix (m := Fin 2)) a b

theorem eval_mul (x y : Cochains k) :
    evaluate k (star k x y) = evaluate k x * evaluate k y := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, eval_entry, entry, Prod.fst_add, map_add,
    Cup.augment_mul, Cup.augment_mul]
  rfl

theorem eval_inc (a : Modes k) : evaluate k (includeModes k a) = origin k a :=
  congrArg (origin k) (coeff_include k a)

theorem eval_d (x : Cochains k) : evaluate k (d k x) = 0 :=
  (congrArg (origin k) (coeff_d k x)).trans (map_zero _)

theorem origin_const (a : Mat k) : origin k (constant k a) = a := rfl
theorem split (a : Mat k) : evaluate k (sectionMap k a) = a := eval_inc k (constant k a)
theorem origin_pole (a : Mat k) : origin k (pole k a) = 0 := rfl
theorem residue_pole (a : Mat k) : residue k (pole k a) = a := rfl

theorem zero_component (a : Mat k) : origin k (constant k a) = 0 ↔ a = 0 := Iff.rfl

theorem pure (a : Modes k) (h : origin k a = 0) : pole k (residue k a) = a :=
  Matrix.ext fun i j => TrivSqZeroExt.ext (congrArg (fun x => x i j) h.symm) rfl

theorem poles_mul (a b : Mat k) : pole k a * pole k b = 0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact (congrArg₂ (· + ·) (TrivSqZeroExt.inr_mul_inr k (a i 0) (b 0 j))
    (TrivSqZeroExt.inr_mul_inr k (a i 1) (b 1 j))).trans (zero_add _)

def modeKernel := LinearMap.ker (origin k)
def strictKernel := LinearMap.ker (evaluate k)

def pureEquiv : modeKernel k ≃ₗ[k] Mat k where
  __ := (residue k).comp (modeKernel k).subtype
  invFun a := ⟨pole k a, LinearMap.mem_ker.mpr (origin_pole k a)⟩
  left_inv x := Subtype.ext (pure k x.val (LinearMap.mem_ker.mp x.property))
  right_inv := residue_pole k

end
end GLC1.ProjectiveLine.MatCup
