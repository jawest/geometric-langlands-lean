import GLCTorusClean
import GLCTorusLeibniz

/-! # Product and Leibniz rule on the normalized total complex -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCTorusAW
noncomputable section
universe u
open GLCTorusFrame GLCTorusTotal GLCFoundations
variable (k : Type u) [Field k] {m n p q r s t : ℕ}

abbrev Arr := Grid (L k)

def product (m n : ℕ) (x y : Arr k) : Arr k :=
  shrink k (mix k m n (expand k x) (expand k y))

theorem product_on (m n : ℕ) (x y : Arr k) : On (m+n) (product k m n x y) :=
  on_along _ (mix_on k m n _ _)

theorem product_add (m n : ℕ) (x y z : Arr k) :
    product k m n (x+y) z = product k m n x z + product k m n y z := by
  rw [product, map_add, mix_add, map_add]
  rfl

theorem product_add_right (m n : ℕ) (x y z : Arr k) :
    product k m n x (y+z) = product k m n x y + product k m n x z := by
  rw [product, map_add, mix_add_right, map_add]
  rfl

theorem product_zero (m n : ℕ) (z : Arr k) : product k m n 0 z = 0 := by
  rw [product, map_zero, mix_zero, map_zero]

theorem product_zero_right (m n : ℕ) (z : Arr k) : product k m n z 0 = 0 := by
  rw [product, map_zero, mix_zero_right, map_zero]

theorem Leibniz {x y : Arr k} (hx : On m x) (hy : On n y) :
    D (L k) (product k m n x y) =
      product k (m+1) n (D (L k) x) y +
      (-1:ℤ)^m • product k m (n+1) x (D (L k) y) := by
  have a : On m (expand k x) := on_along _ hx
  have b : On n (expand k y) := on_along _ hy
  rw [product, shrink, along_D, D_mix k a b, map_add, map_zsmul, expand, along_D, along_D]
  rfl

/-- The product lives on the same normalized total complex as the determinant calculation. -/
def multiply (x : (laurentTotal k).X m) (y : (laurentTotal k).X n) :
    (laurentTotal k).X (m+n) := ⟨product k m n x.val y.val, product_on k m n _ _⟩

theorem closed {x y : Arr k} (hx : On m x) (hy : On n y)
    (h : D (L k) x = 0) (g : D (L k) y = 0) :
    D (L k) (product k m n x y) = 0 := by
  rw [Leibniz k hx hy, h, g, product_zero, product_zero_right, smul_zero, zero_add]

end
end GLCTorusAW
