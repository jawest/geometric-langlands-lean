import GLCTorusUnprojected
import GLCTorusDiagonal

/-! # Comparison with the signed determinant product on canonical lifts -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCTorusAW
noncomputable section
universe u
open GLCTorusFrame GLCTorusTotal GLCFoundations
variable (k : Type u) [Field k] {m n p q r s t : ℕ}

variable [CharZero k]

def lead (x : H k n) : Piece k n n := expand k (canonical k x).val n n

theorem single_lift (x : H k n) :
    expand k (canonical k x).val = point n n (lead k x) := by
  funext i j
  by_cases a : n ≠ i ∨ n ≠ j
  · rw [point_ne _ a]
    by_cases h : i+j=2*n
    · let y := (termToLaurent k (2*n)).inv.hom x
      have e : y.val i j = 0 := only_diagonal k _ (by omega)
      change (((split (deRhamNerve k)).i.f i).f j).hom
        ((((normalizedMap (nerveInclusion k)).f i).f j).hom (y.val i j)) = 0
      rw [e, map_zero, map_zero]
    · exact on_along (split (deRhamNerve k)).i (canonical k x).property i j h
  · push_neg at a
    obtain ⟨rfl,rfl⟩ := a
    rw [point_eq]; rfl

theorem lead_wedge (x : H k m) (y : H k n) :
    wedge k rfl rfl (lead k x) (lead k y) = lead k (cup k x y) := by
  apply Subtype.ext
  rw [wedge_val]
  change (-1:ℤ)^(m*n) • block k rfl (diagonalRep k x) (diagonalRep k y) = diagonalRep k (cup k x y)
  rw [← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one]
  exact (cup_AW k x y).symm

theorem canonical_product (x : H k m) (y : H k n) :
    product k (2*m) (2*n) (canonical k x).val (canonical k y).val =
      (canonical k (cup k x y)).val := by
  rw [product, single_lift, single_lift, mix_point k (show m+m=2*m by omega)
    (show n+n=2*n by omega), pair, lead_wedge, ← single_lift, shrink_expand]

omit [CharZero k] in
theorem unprojected (x y : Arr k) (m n : ℕ) :
    expand k (product k m n x y) = mix k m n (expand k x) (expand k y) :=
  restore_mix k m n x y

end
end GLCTorusAW
