import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Alexander–Whitney cuts and alternating faces

For a fixed bidegree (p,q) with p + q = n, compare cutting every face
of [n+1] with taking faces on the two adjacent cuts of [n+1].
The two extra terms deleting the common vertex cancel. The result
is an equality of signed sums for any weight on pairs of simplex maps.
-/

open CategoryTheory Simplicial SimplexCategory
set_option warningAsError true

namespace GLCFoundations.AlexanderWhitney

variable {p q n : ℕ}

/-- The interval [0,p] of the cut at vertex p. -/
def front (h : p + q = n) : ⦋p⦌ ⟶ ⦋n⦌ :=
  subinterval 0 p (by omega)

/-- The interval [p,n] of the same cut, numbered from zero. -/
def back (h : p + q = n) : ⦋q⦌ ⟶ ⦋n⦌ :=
  subinterval p q (by omega)

/-- The last vertex of the front and the first vertex of the back agree. -/
theorem shared_vertex (h : p + q = n) :
    ⦋0⦌.const ⦋p⦌ (Fin.last p) ≫ front h = ⦋0⦌.const ⦋q⦌ 0 ≫ back h := by
  ext x
  simp [SimplexCategory.const, front, back, subinterval]

/-- In dimension two the middle cut uses edges 01 and 12. -/
theorem triangle_cut :
    front (show 1 + 1 = 2 from rfl) = δ 2 ∧ back (show 1 + 1 = 2 from rfl) = δ 0 := by
  constructor <;> ext i <;> fin_cases i <;> rfl

/-- Enlarge the front interval by one edge. -/
theorem left (h : p + q = n) : p + 1 + q = n + 1 := by omega

/-- Enlarge the back interval by one edge. -/
theorem right (h : p + q = n) : p + (q + 1) = n + 1 := by omega

/-- The first p + 1 cofaces of [n+1]. -/
def leftIndex (h : p + q = n) (i : Fin (p + 1)) : Fin (n + 2) := ⟨i.val, by omega⟩

/-- The remaining q + 1 cofaces of [n+1]. -/
def rightIndex (h : p + q = n) (j : Fin (q + 1)) : Fin (n + 2) :=
  ⟨p + 1 + j.val, by omega⟩

theorem front_left (h : p + q = n) (i : Fin (p + 1)) :
    front h ≫ δ (leftIndex h i) = δ i.castSucc ≫ front (left h) := by
  ext x
  dsimp [front, subinterval, δ, Fin.succAbove, leftIndex]
  split_ifs <;> simp at * <;> omega

theorem back_left (h : p + q = n) (i : Fin (p + 1)) :
    back h ≫ δ (leftIndex h i) = back (left h) := by
  ext x
  dsimp [back, subinterval, δ, Fin.succAbove, leftIndex]
  split_ifs <;> simp at * <;> omega

theorem front_right (h : p + q = n) (j : Fin (q + 1)) :
    front h ≫ δ (rightIndex h j) = front (right h) := by
  ext x
  dsimp [front, subinterval, δ, Fin.succAbove, rightIndex]
  split_ifs <;> simp at *
  omega

theorem back_right (h : p + q = n) (j : Fin (q + 1)) :
    back h ≫ δ (rightIndex h j) = δ j.succ ≫ back (right h) := by
  ext x
  dsimp [back, subinterval, δ, Fin.succAbove, rightIndex]
  split_ifs <;> simp at * <;> omega

/-- Deleting the last vertex of the enlarged front. -/
theorem front_cut (h : p + q = n) :
    δ (Fin.last (p + 1)) ≫ front (left h) = front (right h) := by
  ext x
  dsimp [front, subinterval, δ, Fin.succAbove]
  split_ifs <;> simp at *

/-- Deleting the first vertex of the enlarged back. -/
theorem back_cut (h : p + q = n) :
    δ 0 ≫ back (right h) = back (left h) := by
  ext x
  dsimp [back, subinterval, δ, Fin.succAbove]
  omega

/-- Split the coface sum just before the second block. -/
theorem split_sum {M : Type*} [AddCommMonoid M] (h : p + q = n) (f : Fin (n + 2) → M) :
    ∑ i, f i = (∑ i, f (leftIndex h i)) + ∑ j, f (rightIndex h j) := by
  rw [← Fin.sum_congr' f (show p + 1 + (q + 1) = n + 2 by omega), Fin.sum_univ_add]
  rfl

variable {M : Type*} [AddCommGroup M]

/-- The two cut terms have the same pair of maps with opposite signs. -/
theorem cut_cancel (h : p + q = n) (w : (⦋p⦌ ⟶ ⦋n + 1⦌) → (⦋q⦌ ⟶ ⦋n + 1⦌) → M) :
    (-1 : ℤ) ^ (p + 1) • w (δ (Fin.last (p + 1)) ≫ front (left h)) (back (left h)) +
      (-1 : ℤ) ^ p • w (front (right h)) (δ 0 ≫ back (right h)) = 0 := by
  rw [front_cut h, back_cut h, pow_succ, Int.mul_neg_one, neg_zsmul, neg_add_cancel]

/-- The Alexander–Whitney boundary identity in bidegree (p,q).
The sign on the back boundary includes the front degree p.
The weight may evaluate the pair in any additive commutative group. -/
theorem alternating_faces (h : p + q = n)
    (w : (⦋p⦌ ⟶ ⦋n + 1⦌) → (⦋q⦌ ⟶ ⦋n + 1⦌) → M) :
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • w (front h ≫ δ i) (back h ≫ δ i)) =
      (∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • w (δ i ≫ front (left h)) (back (left h))) +
      (∑ j : Fin (q + 2), (-1 : ℤ) ^ (p + j.val) • w (front (right h)) (δ j ≫ back (right h))) := by
  rw [split_sum h, Fin.sum_univ_castSucc (n := p + 1), Fin.sum_univ_succ (n := q + 1)]
  simp only [front_left, back_left, front_right, back_right, Fin.coe_castSucc, Fin.val_succ,
    Fin.val_zero, Fin.val_last, Nat.add_zero]
  rw [add_assoc, ← add_assoc _ _ (∑ _ : Fin (q + 1), _), cut_cancel h, zero_add]
  simp only [leftIndex, rightIndex, Nat.add_right_comm p 1, Nat.add_assoc p _ 1]

end GLCFoundations.AlexanderWhitney
