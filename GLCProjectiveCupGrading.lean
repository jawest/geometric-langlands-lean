import GLCProjectiveCupCochains

/-! Support in a single total degree and its behavior under the ordered multiplication. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cup
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open Polynomial TwoChart Forms Cech DeRham Sections
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "P" => (k[X] × k[X])
local notation "L" => LaurentPolynomial k

def Supported (n : ℕ) (x : Coordinates k) : Prop :=
  (n ≠ 0 → x.1 = 0) ∧ (n ≠ 1 → x.2.1 = 0) ∧ (n ≠ 2 → x.2.2 = 0)

def Homogeneous (n : ℕ) (x : Cochains k) : Prop := Supported k n (read k x)

private theorem kill {R : Type u} [CommRing R] (a b : R) (m n i j : ℕ)
    (x : m ≠ i → a = 0) (y : n ≠ j → b = 0) (h : m + n ≠ i + j) : a * b = 0 := by
  by_cases e : m = i
  · rw [y (by omega), mul_zero]
  rw [x e, zero_mul]

theorem support_mul {m n : ℕ} {x y : Coordinates k}
    (hx : Supported k m x) (hy : Supported k n y) :
    Supported k (m+n) (multiply k x y) := by
  have a {r : ℕ} {z : Coordinates k} (hz : Supported k r z) (h : r ≠ 0) :
      left k z.1 = 0 := by rw [hz.1 h, map_zero]
  have b {r : ℕ} {z : Coordinates k} (hz : Supported k r z) (h : r ≠ 0) :
      right k z.1 = 0 := by rw [hz.1 h, map_zero]
  have f {r : ℕ} {z : Coordinates k} (hz : Supported k r z) (h : r ≠ 1) :
      z.2.1.1 = 0 := congrArg Prod.fst (hz.2.1 h)
  have g {r : ℕ} {z : Coordinates k} (hz : Supported k r z) (h : r ≠ 1) :
      z.2.1.2 = 0 := congrArg Prod.snd (hz.2.1 h)
  refine ⟨kill _ _ m n 0 0 hx.1 hy.1, fun h => Prod.ext ?_ ?_, fun h => ?_⟩
  · exact (congrArg₂ (· + ·) (kill _ _ m n 0 1 (a hx) (f hy) h)
      (kill _ _ m n 1 0 (f hx) (b hy) h)).trans (zero_add _)
  · exact (congrArg₂ (· + ·) (kill _ _ m n 0 1 hx.1 (g hy) h)
      (kill _ _ m n 1 0 (g hx) hy.1 h)).trans (zero_add _)
  · have p (e : m ≠ 1) : left k x.2.1.2 = 0 := by rw [g hx e, map_zero]
    have q (e : n ≠ 1) : right k y.2.1.2 * T (-2) = 0 := by rw [g hy e, map_zero, zero_mul]
    simp only [multiply, kill _ _ m n 0 2 (a hx) hy.2.2 h, kill _ _ m n 2 0 hx.2.2 (b hy) h,
      kill _ _ m n 1 1 (f hx) q h, kill _ _ m n 1 1 p (f hy) h, add_zero, sub_zero]

theorem graded {m n : ℕ} {x y : Cochains k}
    (hx : Homogeneous k m x) (hy : Homogeneous k n y) :
    Homogeneous k (m+n) (cup k x y) := by
  unfold Homogeneous
  rw [read_cup]
  exact support_mul k hx hy

end
end GLC1.ProjectiveLine.Cup
