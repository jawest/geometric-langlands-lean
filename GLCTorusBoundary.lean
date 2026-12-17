import GLCTorusDiagonal

/-! # Coboundaries in either argument, including degree zero -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCTorusAW
noncomputable section
universe u
open GLCTorusFrame GLCTorusTotal GLCFoundations
variable (k : Type u) [Field k] {m n p q r s t : ℕ}

def Boundary (m : ℕ) (x : Arr k) : Prop :=
  x = 0 ∨ ∃ i, i+1=m ∧ ∃ a, On i a ∧ D (L k) a = x

theorem boundary_add {x y : Arr k} (h : Boundary k m x) (g : Boundary k m y) :
    Boundary k m (x+y) := by
  rcases h with rfl|⟨i,rfl,a,ha,rfl⟩
  · rwa [zero_add]
  rcases g with rfl|⟨j,e,b,hb,rfl⟩
  · rw [add_zero]; exact Or.inr ⟨i,rfl,a,ha,rfl⟩
  obtain rfl := Nat.succ.inj e
  exact Or.inr ⟨j,rfl,a+b,(diagonal (L k) j).add_mem ha hb,map_add _ _ _⟩

theorem boundary_left {x y : Arr k} (h : Boundary k m x) (hy : On n y)
    (g : D (L k) y = 0) : Boundary k (m+n) (product k m n x y) := by
  rcases h with rfl|⟨i,rfl,a,ha,rfl⟩
  · exact Or.inl (product_zero k _ _ _)
  refine Or.inr ⟨i+n,by omega,_,product_on k i n a y,?_⟩
  rw [Leibniz k ha hy, g, product_zero_right, smul_zero, add_zero]

theorem boundary_right {x y : Arr k} (hx : On m x) (g : D (L k) x = 0)
    (h : Boundary k n y) : Boundary k (m+n) (product k m n x y) := by
  rcases h with rfl|⟨i,rfl,b,hb,rfl⟩
  · exact Or.inl (product_zero_right k _ _ _)
  refine Or.inr ⟨m+i,by omega,(-1:ℤ)^m • product k m i x b,
    by rw [← Int.cast_smul_eq_zsmul k]; exact (diagonal (L k) (m+i)).smul_mem _ (product_on k _ _ _ _),?_⟩
  rw [map_zsmul, Leibniz k hx hb, g, product_zero, zero_add, smul_smul,
    ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

theorem change_representatives {x x' y y' : Arr k} (hx : On m x') (hy : On n y)
    (h : D (L k) x' = 0) (g : D (L k) y = 0)
    (a : Boundary k m (x-x')) (b : Boundary k n (y-y')) :
    Boundary k (m+n) (product k m n x y - product k m n x' y') := by
  have e : product k m n x y = product k m n (x-x') y + product k m n x' y := by
    rw [← product_add, sub_add_cancel]
  have f : product k m n x' y = product k m n x' (y-y') + product k m n x' y' := by
    rw [← product_add_right, sub_add_cancel]
  rw [e, f, ← add_assoc, add_sub_cancel_right]
  exact boundary_add k (boundary_left k a hy g) (boundary_right k hx h b)

end
end GLCTorusAW
