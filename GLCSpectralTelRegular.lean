import GLCSpectralTelComparison

/-! # Regular module comparison in the existing Laurent grading -/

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

open Finsupp
variable (k : Type u) [Field k]

abbrev regular := model (augModel k)

def stamp : Stages k[X] →ₗ[k] LP k :=
  ((unitCoord k).toLinearMap.restrictScalars k).comp (evaluate k k[X])

theorem stamp_single (n : ℕ) (p : k[X]) :
    stamp k (single n p) = Polynomial.toLaurent p * T (-(n:ℤ)) := by
  change unitCoord k (evaluate k k[X] _) = _
  rw [eval_single,unit_tmul]

theorem stamp_zero (p : k[X]) : stamp k (single 0 p) = Polynomial.toLaurent p := by
  rw [stamp_single,Nat.cast_zero,neg_zero,T_zero,mul_one]

theorem stamp_gap (x : Stages k[X]) : stamp k (gap (regular k) x) = 0 := by
  change unitCoord k (evaluate k k[X] _) = _
  rw [eval_gap (regular k) (regular_action k),map_zero]

theorem stamp_exact (x : Stages k[X]) (hx : stamp k x = 0) :
    ∃ z, gap (regular k) z = x :=
  eval_exact (regular k) (regular_action k) _ ((unitCoord k).injective (hx.trans (map_zero _).symm))

theorem stamp_period (x : Stages k[X]) :
    stamp k (each (regular k).T x) = T 1 * stamp k x := by
  change unitCoord k (evaluate k k[X] _) = T 1 * unitCoord k (evaluate k k[X] x)
  rw [eval_T (regular k) (regular_action k),map_smul,smul_eq_mul]

theorem stamp_degree (x : Stages k[X]) (hx : x ∈ pieces (regular k) i) :
    stamp k x ∈ weight k i := by
  have e : ∑ n ∈ x.support, single n (x n) = x := sum_single x
  rw [← e,map_sum]
  apply Submodule.sum_mem
  intro n _
  change unitCoord k (evaluate k k[X] _) ∈ _
  rw [eval_single]
  simpa only [show 2 * -(n:ℤ) + (i+2*n) = i by omega] using
    tmul_weight k (power_weight k (-(n:ℤ))) (x n) (hx n)

theorem stamp_surj (a : LP k) (h : a ∈ weight k i) :
    ∃ x ∈ pieces (regular k) i, stamp k x = a := by
  rcases h with rfl|⟨n,c,hn,rfl⟩
  · exact ⟨0,Submodule.zero_mem _,map_zero _⟩
  refine ⟨c • single (-n).toNat ((Polynomial.X : k[X]) ^ n.toNat),
    Submodule.smul_mem _ _ (piece_single _ _ ?_),?_⟩
  · rw [show i + 2*((-n).toNat:ℤ) = 2*(n.toNat:ℤ) by omega]
    exact variable_degree k _
  · rw [map_smul,stamp_single,Polynomial.toLaurent_X_pow,← T_add,
      show (n.toNat:ℤ) + -((-n).toNat:ℤ) = n by omega]

theorem reflect_degree (p : k[X]) (hp : Polynomial.toLaurent p ∈ weight k i) :
    p ∈ (regular k).gr i := by
  apply (point_degree k _).mpr
  intro m hm
  change p.coeff m = 0
  have e : Polynomial.toLaurent p (m:ℤ) = p.coeff m :=
    mapDomain_apply Nat.cast_injective p.toFinsupp m
  rw [← e]
  rcases hp with h|⟨n,c,hn,h⟩
  · rw [h]; rfl
  · rw [h,smul_apply,T_apply,if_neg (by omega),smul_zero]

end
end GLCSpectral.Koszul.Telescope
