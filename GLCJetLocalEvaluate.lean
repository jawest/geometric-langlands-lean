import GLCJetLocalEquiv

open Algebra TensorProduct KaehlerDifferential
namespace GLCJet.LocalChart
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 110000
variable {k : Type u} {A : Type v} {R : Type w}
  [CommRing k] [CommRing A] [CommRing R] [Algebra k A] [Algebra k R]

def pairEval (f g : A →ₐ[k] R) : Pair k A →ₐ[k] R :=
  Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)

theorem pairEval_diagonal (f g : A →ₐ[k] R) (N : Ideal R)
    (h : ∀ a, g a - f a ∈ N) :
    Ideal.map (pairEval f g).toRingHom (ideal k A) ≤ N := by
  apply Ideal.map_le_iff_le_comap.mpr
  rw [show ideal k A = _ from (KaehlerDifferential.span_range_eq_ideal k A).symm, Ideal.span_le]
  rintro _ ⟨a,rfl⟩
  change pairEval f g ((1 : A) ⊗ₜ[k] a - a ⊗ₜ[k] (1 : A)) ∈ N
  rw [map_sub, pairEval, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
    map_one, map_one, one_mul, mul_one]
  exact h a

theorem pairEval_kills (n : ℕ) (f g : A →ₐ[k] R) (N : Ideal R)
    (h : ∀ a, g a - f a ∈ N) (hn : N ^ (n+1) ≤ ⊥)
    (z : Pair k A) (hz : z ∈ ideal k A ^ (n+1)) :
    pairEval f g z = 0 := by
  have H : Ideal.map (pairEval f g).toRingHom (ideal k A ^ (n+1)) ≤ ⊥ := by
    rw [Ideal.map_pow]
    exact (Ideal.pow_right_mono (pairEval_diagonal f g N h) _).trans hn
  exact Ideal.mem_bot.mp (H (Ideal.mem_map_of_mem (pairEval f g).toRingHom hz))

def evaluate (n : ℕ) (f g : A →ₐ[k] R) (N : Ideal R)
    (h : ∀ a, g a - f a ∈ N) (hn : N ^ (n+1) ≤ ⊥) : Jets k A n →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (pairEval f g) (pairEval_kills n f g N h hn)

theorem evaluate_left (n : ℕ) (f g : A →ₐ[k] R) (N : Ideal R)
    (h : ∀ a, g a - f a ∈ N) (hn : N ^ (n+1) ≤ ⊥) (a : A) :
    evaluate n f g N h hn (left k A n a) = f a := by
  change pairEval f g (a ⊗ₜ[k] (1 : A)) = f a
  rw [pairEval, Algebra.TensorProduct.lift_tmul, map_one, mul_one]

theorem evaluate_right (n : ℕ) (f g : A →ₐ[k] R) (N : Ideal R)
    (h : ∀ a, g a - f a ∈ N) (hn : N ^ (n+1) ≤ ⊥) (a : A) :
    evaluate n f g N h hn (right k A n a) = g a := by
  change pairEval f g ((1 : A) ⊗ₜ[k] a) = g a
  rw [pairEval, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

end
end GLCJet.LocalChart
