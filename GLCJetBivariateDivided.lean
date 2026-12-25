import GLCJetDividedLeibniz

open Finset Function
namespace GLCJet.DividedPower
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem iterate_map_smul (D : Derivation ℚ R R) (n : ℕ) (q : ℚ) (x : R) :
    ((D : R → R)^[n]) (q • x) = q • ((D : R → R)^[n]) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact D.toLinearMap.map_smul q _

theorem divided_commute (D E : Derivation ℚ R R)
    (h : Function.Commute (D : R → R) (E : R → R)) (i j : ℕ) :
    Function.Commute (iterate D i) (iterate E j) := by
  intro x
  have hh := (h.iterate_iterate i j) x
  unfold iterate
  rw [iterate_map_smul, iterate_map_smul, smul_smul, smul_smul, hh, mul_comm]

def mixed (D E : Derivation ℚ R R) (i j : ℕ) (x : R) : R :=
  iterate D i (iterate E j x)

theorem mixed_mul (D E : Derivation ℚ R R) (i j : ℕ) (a b : R) :
    mixed D E i j (a*b) = ∑ uv ∈ antidiagonal j, ∑ st ∈ antidiagonal i,
      mixed D E st.1 uv.1 a * mixed D E st.2 uv.2 b := by
  have h : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → R),
      iterate D i (∑ z ∈ s, f z) = ∑ z ∈ s, iterate D i (f z) := by
    intro s f
    unfold iterate
    have h₁ : ∀ n : ℕ, ((D : R → R)^[n]) (∑ z ∈ s, f z) =
        ∑ z ∈ s, ((D : R → R)^[n]) (f z) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [Function.iterate_succ_apply', ih, map_sum]
    rw [h₁, Finset.smul_sum]
  unfold mixed
  rw [iterate_mul, h]
  apply Finset.sum_congr rfl
  intro z _
  exact iterate_mul D i _ _

theorem mixed_compose (D E : Derivation ℚ R R)
    (h : Function.Commute (D : R → R) (E : R → R)) (i j k l : ℕ) (x : R) :
    mixed D E i j (mixed D E k l x) =
      (((i+k).choose i : ℚ) * ((j+l).choose j : ℚ)) • mixed D E (i+k) (j+l) x := by
  unfold mixed
  rw [← divided_commute D E h k j (iterate E l x), iterate_compose, iterate_compose]
  simp only [iterate, iterate_map_smul, smul_smul]
  ring_nf

end
end GLCJet.DividedPower
