import GLCTorusBlock
import GLCTorusPoint

/-! # Alexander–Whitney multiplication on finite total diagonals -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCTorusAW
noncomputable section
universe u
open GLCTorusFrame GLCTorusTotal GLCFoundations
variable (k : Type u) [Field k] {m n p q r s t : ℕ}

abbrev Raw := Grid (U k)

def pair (p q r s : ℕ) (x : Piece k p q) (y : Piece k r s) : Raw k :=
  point (p+r) (q+s) (wedge k rfl rfl x y)

theorem pair_add (x z : Piece k p q) (y : Piece k r s) :
    pair k p q r s (x+z) y = pair k p q r s x y + pair k p q r s z y := by
  rw [pair, pair, pair, ← point_add]
  refine congrArg (fun v : Piece k (p+r) (q+s) => point (X := U k) (p+r) (q+s) v) ?_
  apply Subtype.ext
  change _ = (wedge k _ _ x y).val + (wedge k _ _ z y).val
  rw [wedge_val, wedge_val, wedge_val, Submodule.coe_add, block, block, block, map_add, add_mul, smul_add]

theorem pair_add_right (x : Piece k p q) (y z : Piece k r s) :
    pair k p q r s x (y+z) = pair k p q r s x y + pair k p q r s x z := by
  rw [pair, pair, pair, ← point_add]
  refine congrArg (fun v : Piece k (p+r) (q+s) => point (X := U k) (p+r) (q+s) v) ?_
  apply Subtype.ext
  change _ = (wedge k _ _ x y).val + (wedge k _ _ x z).val
  rw [wedge_val, wedge_val, wedge_val, Submodule.coe_add, block, block, block, map_add, mul_add, smul_add]

theorem pair_zero (p q : ℕ) (y : Piece k r s) : pair k p q r s 0 y = 0 := by
  simpa using (pair_add k (0 : Piece k p q) 0 y).symm

theorem pair_zero_right (r s : ℕ) (x : Piece k p q) : pair k p q r s x 0 = 0 := by
  simpa using (pair_add_right k x (0 : Piece k r s) 0).symm

def mix (m n : ℕ) (x y : Raw k) : Raw k :=
  ∑ a ∈ Finset.antidiagonal m, ∑ b ∈ Finset.antidiagonal n,
    pair k a.1 a.2 b.1 b.2 (x a.1 a.2) (y b.1 b.2)

theorem mix_add (m n : ℕ) (x z y : Raw k) :
    mix k m n (x+z) y = mix k m n x y + mix k m n z y := by
  simp only [mix, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact pair_add k _ _ _

theorem mix_add_right (m n : ℕ) (x y z : Raw k) :
    mix k m n x (y+z) = mix k m n x y + mix k m n x z := by
  simp only [mix, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact pair_add_right k _ _ _

theorem mix_zero (m n : ℕ) (y : Raw k) : mix k m n 0 y = 0 := by
  simpa using (mix_add k m n 0 0 y).symm

theorem mix_zero_right (m n : ℕ) (x : Raw k) : mix k m n x 0 = 0 := by
  simpa using (mix_add_right k m n x 0 0).symm

theorem mix_point (a : p+q=m) (b : r+s=n) (x : Piece k p q) (y : Piece k r s) :
    mix k m n (point p q x) (point r s y) = pair k p q r s x y := by
  rw [mix, Finset.sum_eq_single_of_mem (p,q) (Finset.mem_antidiagonal.mpr a)]
  · rw [Finset.sum_eq_single_of_mem (r,s) (Finset.mem_antidiagonal.mpr b)]
    · rw [point_eq, point_eq]
    · rintro ⟨i,j⟩ _ h
      have e : r ≠ i ∨ s ≠ j := by simp only [ne_eq, Prod.mk.injEq] at h; omega
      rw [point_ne _ e, pair_zero_right]
  · rintro ⟨i,j⟩ _ h
    have e : p ≠ i ∨ q ≠ j := by simp only [ne_eq, Prod.mk.injEq] at h; omega
    exact Finset.sum_eq_zero fun _ _ => by rw [point_ne _ e, pair_zero]

theorem mix_on (m n : ℕ) (x y : Raw k) : On (m+n) (mix k m n x y) := by
  apply (diagonal (U k) (m+n)).sum_mem
  intro a ha
  apply (diagonal (U k) (m+n)).sum_mem
  intro b hb
  rw [Finset.mem_antidiagonal] at ha hb
  exact point_on _ (by omega)

end
end GLCTorusAW
