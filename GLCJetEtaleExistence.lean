import GLCJetEtaleComposition

/-! Normalized transport on the actual finite principal parts, over a one-variable
formally étale polynomial chart. -/
namespace GLCJet.OneVariable
open Translation SecondDiagonal KaehlerDifferential Finset
open EtalePolynomialFaces (actualPair actualPairRestrict actualCocycle
  actual_etale_cocycle_first_jet_unique)
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 1150
set_option synthInstance.maxHeartbeats 200000

variable (k B : Type) [CommRing k] [CommRing B] [Algebra k B]
variable [Algebra (MvPolynomial (Fin 1) k) B]
variable [IsScalarTower k (MvPolynomial (Fin 1) k) B]
variable [Algebra.FormallyEtale (MvPolynomial (Fin 1) k) B]
variable {m : Type*} [Fintype m] [DecidableEq m]
local notation "M" => Matrix m m B
local notation "x" => coord k B
local notation "d" => direction k B

section
variable [Algebra ℚ B]

def transport (U : M) (n : ℕ) : Matrix m m (actualPair k B n) :=
  pair k B n x (terms d U)

theorem cut (U : M) {e n : ℕ} (h : e ≤ n) :
    (actualPairRestrict k B h).mapMatrix (transport k B U n) = transport k B U e :=
  pair_cut k B h x (terms d U)

theorem unit (U : M) (n : ℕ) : IsUnit (transport k B U n) := by
  let I := ideal k B
  let f := Ideal.Quotient.mk (I^(n+1))
  have hi : (Ideal.map f I)^(n+1) = ⊥ := by
    rw [← Ideal.map_pow,Ideal.map_quotient_self]
  apply invertible k B (Ideal.map f I) n hi (LocalChart.left k B n).toRingHom
    (LocalChart.right k B n).toRingHom _ _ U
  · intro r
    exact ((LocalChart.left k B n).commutes r).trans ((LocalChart.right k B n).commutes r).symm
  · intro b
    have h := Ideal.mem_map_of_mem f (one_smul_sub_smul_one_mem_ideal k b)
    rw [map_sub] at h
    exact h

/-- The three points agree exactly on k and modulo the diagonal on all of B. -/
theorem all_orders (U : M) (n : ℕ) :
    IsUnit (transport k B U n) ∧
    (actualPairRestrict k B (Nat.zero_le n)).mapMatrix (transport k B U n) = 1 ∧
    actualCocycle k B n (transport k B U n) := by
  refine ⟨unit k B U n,normalized k B n x (terms d U) rfl,?_⟩
  let I := Ideal.map (TripleChart.q k B n).toRingHom (totalIdeal k B)
  have hi : I^(n+1) = ⊥ := by
    change (Ideal.map (Ideal.Quotient.mk ((totalIdeal k B)^(n+1))) (totalIdeal k B))^(n+1) = ⊥
    rw [← Ideal.map_pow,Ideal.map_quotient_self]
  have jump (i j : Fin 3) (b : B) : point k B n j b - point k B n i b ∈ I := by
    have h : TripleChart.pointAt k B j b - TripleChart.pointAt k B i b ∈ totalIdeal k B := by
      change collapse k B _ = 0
      rw [map_sub,TripleChart.collapse_pointAt,TripleChart.collapse_pointAt,sub_self]
    have v := Ideal.mem_map_of_mem (TripleChart.q k B n).toRingHom h
    rw [map_sub] at v
    exact v
  have base (r : k) : point k B n 0 (algebraMap k B r) = point k B n 1 (algebraMap k B r) :=
    (((TripleChart.q k B n).comp (TripleChart.pointAt k B 0)).commutes r).trans
      (((TripleChart.q k B n).comp (TripleChart.pointAt k B 1)).commutes r).symm
  rw [transport,actualCocycle,edge,edge,edge,compose k B I n hi _ _ base (jump 0 1) U (jump 1 2 x),
    add_comm (point k B n 1 x - point k B n 0 x),sub_add_sub_cancel]

theorem first_jet (U : M) {n : ℕ} (h : 1 ≤ n) :
    (actualPairRestrict k B h).mapMatrix (transport k B U n) =
      1 + Diagonal.cotangentInclusion k B (D k B x) • (Diagonal.left k B).mapMatrix U := by
  rw [cut,transport,pair,sumAt,series]
  simp only [sum_range_succ,range_zero,sum_empty,zero_add,pow_zero,one_smul,pow_one,
    first,show terms d U 0 = 1 from rfl,map_one]
  rw [← Diagonal.right_sub_left]
  rfl
end

/-- Only the base needs a supplied rational algebra structure. -/
theorem exists_unique [Algebra ℚ k] (U : M) (n : ℕ) (hn : 1 ≤ n) :
    ∃! T : Matrix m m (actualPair k B n), IsUnit T ∧
      (actualPairRestrict k B (Nat.zero_le n)).mapMatrix T = 1 ∧
      actualCocycle k B n T ∧
      (actualPairRestrict k B hn).mapMatrix T =
        1 + Diagonal.cotangentInclusion k B (D k B x) • (Diagonal.left k B).mapMatrix U := by
  letI : Algebra ℚ B := ((algebraMap k B).comp (algebraMap ℚ k)).toAlgebra
  obtain ⟨a,b,c⟩ := all_orders k B U n
  refine ⟨transport k B U n,⟨a,b,c,first_jet k B U hn⟩,?_⟩
  rintro T ⟨_,h0,hc,h1⟩
  exact actual_etale_cocycle_first_jet_unique k (Fin 1) B n hn T (transport k B U n)
    hc c h0 b (h1.trans (first_jet k B U hn).symm)

end
end GLCJet.OneVariable
