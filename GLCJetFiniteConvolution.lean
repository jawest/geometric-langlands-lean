import GLCJetTransportCoefficientProduct

open Finset
namespace GLCJet.OrdinaryTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000

variable {R : Type*} [CommRing R]

def finiteSeries (N : ℕ) (x : R) (f : ℕ → R) : R :=
  ∑ i ∈ range N, f i * x^i

theorem finiteSeries_mul (N : ℕ) (x : R) (hx : x^N = 0) (f g : ℕ → R) :
    finiteSeries N x f * finiteSeries N x g =
      finiteSeries N x (fun d => ∑ ij ∈ antidiagonal d, f ij.1 * g ij.2) := by
  unfold finiteSeries
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let S := range N ×ˢ range N
  let s : ℕ × ℕ → ℕ := fun ij => ij.1 + ij.2
  let k : ℕ × ℕ → R := fun ij => f ij.1 * g ij.2 * x^(s ij)
  trans ∑ ij ∈ S, k ij
  · unfold S
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [k,s,pow_add]
    ring
  symm
  calc
    (∑ i ∈ range N, (∑ ij ∈ antidiagonal i, f ij.1 * g ij.2) * x^i) =
        ∑ i ∈ range N, ∑ ij ∈ S.filter (fun ij => s ij = i), k ij := by
      apply Finset.sum_congr rfl
      intro i hi
      have he : antidiagonal i = S.filter (fun ij => s ij = i) := by
        ext ij
        simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range, s, mem_antidiagonal]
        have hi' := Finset.mem_range.mp hi
        omega
      rw [Finset.sum_mul, ← he]
      apply Finset.sum_congr rfl
      intro ij hij
      simp only [k,s, mem_antidiagonal.mp hij]
    _ = ∑ ij ∈ S.filter (fun ij => s ij ∈ range N), k ij :=
      Finset.sum_fiberwise_eq_sum_filter S (range N) s k
    _ = ∑ ij ∈ S, k ij := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro ij hij hz
      have hn : N ≤ s ij := by
        simp only [Finset.mem_filter, hij, true_and, Finset.mem_range] at hz
        omega
      have aux : x^(s ij) = 0 := by
        rw [← Nat.add_sub_of_le hn, pow_add, hx, zero_mul]
      simp [k, aux]

def rectangular (N : ℕ) (x y : R) (f : ℕ → ℕ → R) : R :=
  finiteSeries N y (fun j => finiteSeries N x (fun i => f i j))

theorem rectangular_mul (N : ℕ) (x y : R) (hx : x^N=0) (hy : y^N=0)
    (f g : ℕ → ℕ → R) :
    rectangular N x y f * rectangular N x y g =
      rectangular N x y (fun i j => ∑ uv ∈ antidiagonal j, ∑ st ∈ antidiagonal i,
        f st.1 uv.1 * g st.2 uv.2) := by
  unfold rectangular
  rw [finiteSeries_mul N y hy]
  apply congrArg (finiteSeries N y)
  funext j
  simp_rw [finiteSeries_mul N x hx]
  unfold finiteSeries
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

end GLCJet.OrdinaryTransport
