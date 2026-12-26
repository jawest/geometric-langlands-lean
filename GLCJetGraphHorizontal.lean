import GLCJetGraphShear
import GLCFirstJetsSplit

/-! The first-order defect is dH + VH − HU in the convention ∇ = d + U.
We use the actual square of the diagonal ideal and the Kähler inclusion. -/
namespace GLCJet.GraphShear
open KaehlerDifferential Diagonal Matrix
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]
variable {m n : Type w} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
local notation "inc" => cotangentInclusion k A
local notation "O" => Ω[A⁄k]

def first (U : Matrix m m O) : Matrix m m (Parts k A) := 1 + U.map (cotangentInclusion k A)

/-- Entrywise defect of the horizontal-map equation, for a rectangular H. -/
def errorForm (U : Matrix m m O) (V : Matrix n n O) (H : Matrix n m A) (i : n) (j : m) : O :=
  D k A (H i j) + (∑ b, H b j • V i b) - ∑ a, H i a • U a j

theorem cotangent_right (a : A) (ω : O) : inc (a • ω) = inc ω * right k A a := by
  have h : right k A a = inc (D k A a) + left k A a :=
    sub_eq_iff_eq_add.mp (right_sub_left k A a)
  rw [h, mul_add, cotangent_mul, zero_add, mul_comm, cotangent_left]

theorem first_defect (U : Matrix m m O) (V : Matrix n n O) (H : Matrix n m A)
    (i : n) (j : m) :
    (first k A V * H.map (right k A) - H.map (left k A) * first k A U) i j =
      inc (errorForm k A U V H i j) := by
  rw [first, first, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    errorForm, map_sub, map_add, ← right_sub_left, map_sum, map_sum]
  simp only [Matrix.map_apply, ← cotangent_left, ← cotangent_right]
  abel

theorem first_fixed_iff (U : Matrix m m O) (V : Matrix n n O) (H : Matrix n m A) :
    change (H.map (left k A)) (H.map (right k A)) (block (first k A U) (first k A V)) =
      block (first k A U) (first k A V) ↔ ∀ i j, errorForm k A U V H i j = 0 := by
  rw [fixed_iff, ← sub_eq_zero, ← Matrix.ext_iff]
  simp only [first_defect, Matrix.zero_apply]
  have hinj : Function.Injective (cotangentInclusion k A) := by
    intro a b h
    apply (KaehlerDifferential.ideal k A).cotangentEquivIdeal.injective
    exact Subtype.ext h
  simp only [map_eq_zero_iff _ hinj]

end
end GLCJet.GraphShear
