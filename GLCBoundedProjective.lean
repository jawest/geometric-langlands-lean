import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-! A bounded-above complex of projectives is K-projective. The downward
recursion works even if the source is unbounded below. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace GLCBoundedProjective
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

variable {C : Type u} [Category.{v} C] [Abelian C]
  {P Y : CochainComplex C ℤ} (N : ℤ) [P.IsStrictlyLE N]
  (proj : ∀ i, Projective (P.X i))

open Preadditive
variable (hy : Y.Acyclic) (f : P ⟶ Y)

/-- Keep precisely the cycle condition and the identity needed at
the next step of the downward recursion. -/
def Residue (i : ℤ) :=
  {x : P.X i ⟶ Y.X i // x ≫ Y.d i (i+1) = 0 ∧
    ∀ j : ℤ, P.d j i ≫ x = P.d j i ≫ f.f i}

def solve (i j : ℤ) (h : j+1 = i) (x : Residue f i) : P.X i ⟶ Y.X j :=
  letI := proj i
  ((exactAt_iff' Y j i (i+1) (ComplexShape.prev_eq' _ h)
    (ComplexShape.next_eq' _ rfl)).mp (hy i)).liftFromProjective x.val x.property.1

omit [P.IsStrictlyLE N] in
theorem solve_eq (i j : ℤ) (h : j+1 = i) (x : Residue f i) :
    solve proj hy f i j h x ≫ Y.d j i = x.val := by
  letI := proj i
  exact ((exactAt_iff' Y j i (i+1) (ComplexShape.prev_eq' _ h)
    (ComplexShape.next_eq' _ rfl)).mp (hy i)).liftFromProjective_comp x.val x.property.1

def step (i : ℤ) (x : Residue f (i+1)) : Residue f i :=
  ⟨f.f i - P.d i (i+1) ≫ solve proj hy f (i+1) i rfl x, by
    constructor
    · rw [sub_comp, f.comm, Category.assoc, solve_eq, x.property.2, sub_self]
    · intro j
      rw [comp_sub, ← Category.assoc, d_comp_d, zero_comp, sub_zero]⟩

def residual (i : ℤ) : Residue f i :=
  if h : N < i then
    ⟨0, zero_comp, fun j => (P.isZero_of_isStrictlyLE N i h).eq_of_src 0 (f.f i) |>
      congrArg (fun g => P.d j i ≫ g)⟩
  else step proj hy f i (residual (i+1))
termination_by (N+1-i).toNat
decreasing_by omega

def backward (i j : ℤ) : P.X i ⟶ Y.X j :=
  if h : j+1 = i then solve proj hy f i j h (residual N proj hy f i) else 0

def null : Homotopy f 0 where
  hom := backward N proj hy f
  zero := by
    intro i j e
    exact dif_neg (show ¬ j+1 = i from e)
  comm := by
    intro i
    by_cases h : N < i
    · exact (P.isZero_of_isStrictlyLE N i h).eq_of_src _ _
    have t : i-1+1 = i := by omega
    have e : residual N proj hy f i = step proj hy f i (residual N proj hy f (i+1)) := by
      rw [residual, dif_neg h]
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i+1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i-1) i from t),
      zero_f_apply, add_zero, backward, dif_pos rfl, backward, dif_pos t, solve_eq, e]
    dsimp only [step]
    rw [add_comm, sub_add_cancel]

end
end GLCBoundedProjective
