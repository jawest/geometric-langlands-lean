import GLCSpectralGammaUnit
import GLCSpectralGammaPower

/-! # Clearing a finite homogeneous Laurent tensor without losing its degree -/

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

open Finsupp TensorProduct
variable [Module k[X] V] [IsScalarTower k k[X] V]
  (C : Data k V) (h : ∀ (p : k[X]) x, action C p x = p • x)

theorem clear_stage (x : Stages V) (hx : x ∈ pieces C i)
    (N : ℕ) (hN : ∀ n ∈ x.support, n ≤ N) :
    ∃ a ∈ C.gr (i+2*N), (unitMap C h).f a = ((localized C h).T ^ N) (evaluate k V x) := by
  refine ⟨∑ n ∈ x.support, (C.T ^ (N-n)) (x n),?_,?_⟩
  · apply Submodule.sum_mem
    intro n hn
    have e := hN n hn
    rw [show i+2*N = i+2*n+2*((N-n:ℕ):ℤ) by omega]
    exact power_degree C _ (hx n)
  · have e : ∑ n ∈ x.support, single n (x n) = x := sum_single x
    conv_rhs => rw [← e]
    rw [map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [power_map,eval_single,← cancel_pole C h n (x n),← Module.End.mul_apply,
      ← pow_add,Nat.sub_add_cancel (hN n hn)]

theorem clear (y : Change k V) (hy : y ∈ (localized C h).gr i) :
    ∃ n : ℕ, ∃ a ∈ C.gr (i+2*n), (unitMap C h).f a = ((localized C h).T ^ n) y := by
  obtain ⟨x,hx,rfl⟩ := hy
  exact ⟨x.support.sup id,clear_stage C h x hx _ (fun n hn => Finset.le_sup (f := id) hn)⟩

theorem pole_degree (n : ℕ) {x : V} (hx : x ∈ C.gr (i+2*n)) :
    (T (-(n:ℤ)) : LP k) ⊗ₜ[k[X]] x ∈ (localized C h).gr i :=
  ⟨single n x,piece_single _ _ hx,eval_single _ _ _ _⟩

end
end GLCSpectral.Koszul.Telescope
