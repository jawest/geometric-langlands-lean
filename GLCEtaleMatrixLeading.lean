import GLCEtaleLeadingFaces
import GLCJetMatrixLeadingCancellation

open Algebra TensorProduct MvPolynomial Matrix
namespace GLCJet.EtalePolynomialFaces
noncomputable section
universe u w
set_option autoImplicit false
set_option warningAsError true
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 4000000
set_option maxRecDepth 2400

variable (k : Type u) [CommRing k] (σ : Type u)
variable (B : Type u) [CommRing B] [Algebra k B] [Algebra (P k σ) B]
variable [IsScalarTower k (P k σ) B] [Algebra.FormallyEtale (P k σ) B]
local notation "I" => MixedPairCoordinates.variablesIdeal σ B
local notation "J" => MixedTripleCoordinates.variablesIdeal σ B

abbrev triplePolyJet (n : ℕ) :=
  MvPolynomial (σ ⊕ σ) B ⧸ (J^(n+1))

def triplePositive (n : ℕ) : Ideal (triplePolyJet σ B n) :=
  Ideal.map (Ideal.Quotient.mk (J^(n+1))) J

theorem triplePositive_top (n : ℕ) :
    triplePositive σ B n ^ (n+1) = ⊥ := by
  rw [triplePositive, ← Ideal.map_pow, Ideal.map_quotient_self]

def facePolynomial (n : ℕ) (i j : Fin 3) :
    MvPolynomial σ B →+* triplePolyJet σ B n :=
  (edgeCoordinate k σ B n i j).comp (Ideal.Quotient.mk _)

theorem facePolynomial_preserves_pow (n m : ℕ) (i j : Fin 3)
    (hg : ∀ r : σ, facePolynomial k σ B n i j (X r) ∈ triplePositive σ B n)
    (p : MvPolynomial σ B) (hp : p ∈ I^m) :
    facePolynomial k σ B n i j p ∈ triplePositive σ B n ^ m := by
  have h : Ideal.map (facePolynomial k σ B n i j) I ≤ triplePositive σ B n :=
    Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr (by
      rintro _ ⟨r,rfl⟩
      exact hg r))
  have hp' := Ideal.mem_map_of_mem (facePolynomial k σ B n i j) hp
  rw [Ideal.map_pow] at hp'
  exact Ideal.pow_right_mono h _ hp'

theorem face01_preserves_pow (n m : ℕ) (p : MvPolynomial σ B) (hp : p ∈ I^m) :
    facePolynomial k σ B n 0 1 p ∈ triplePositive σ B n ^ m := by
  apply facePolynomial_preserves_pow k σ B n m 0 1 _ p hp
  intro r
  change edgeCoordinate k σ B n 0 1 (Ideal.Quotient.mk _ (X r)) ∈ _
  rw [step_on_01]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self (Sum.inl r)))

theorem face12_preserves_pow (n m : ℕ) (p : MvPolynomial σ B) (hp : p ∈ I^m) :
    facePolynomial k σ B n 1 2 p ∈ triplePositive σ B n ^ m := by
  apply facePolynomial_preserves_pow k σ B n m 1 2 _ p hp
  intro r
  change edgeCoordinate k σ B n 1 2 (Ideal.Quotient.mk _ (X r)) ∈ _
  rw [step_on_12]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self (Sum.inr r)))

variable {ι : Type w} [Fintype ι] [DecidableEq ι]

def etaleMatrixCocycle (n : ℕ) (M : Matrix ι ι (MvPolynomial σ B)) : Prop :=
  (facePolynomial k σ B n 0 1).mapMatrix M *
    (facePolynomial k σ B n 1 2).mapMatrix M =
    (facePolynomial k σ B n 0 2).mapMatrix M

open Classical in
theorem etale_matrix_cocycle_next [Algebra ℚ B] (n : ℕ) (hn : 1 < n)
    (M N : Matrix ι ι (MvPolynomial σ B))
    (HM : etaleMatrixCocycle k σ B n M) (HN : etaleMatrixCocycle k σ B n N)
    (M0 : ∀ a b, (M-1) a b ∈ I) (N0 : ∀ a b, (N-1) a b ∈ I)
    (H : ∀ a b, (M-N) a b ∈ I^n) (a b : ι) :
    (M-N) a b ∈ I^(n+1) := by
  let f := facePolynomial k σ B n 0 1
  let g := facePolynomial k σ B n 1 2
  let h := facePolynomial k σ B n 0 2
  let L := triplePositive σ B n
  have gn : ∀ i j, (g.mapMatrix M - 1) i j ∈ L := by
    intro i j
    have e := face12_preserves_pow k σ B n 1 ((M-1) i j) (by simpa using M0 i j)
    change (g.mapMatrix (M-1)) i j ∈ L^1 at e
    simpa only [map_sub, map_one, pow_one] using e
  have fn : ∀ i j, (f.mapMatrix N - 1) i j ∈ L := by
    intro i j
    have e := face01_preserves_pow k σ B n 1 ((N-1) i j) (by simpa using N0 i j)
    change (f.mapMatrix (N-1)) i j ∈ L^1 at e
    simpa only [map_sub, map_one, pow_one] using e
  have fd : ∀ i j, (f.mapMatrix M - f.mapMatrix N) i j ∈ L^n := by
    intro i j
    have e := face01_preserves_pow k σ B n n ((M-N) i j) (H i j)
    change (f.mapMatrix (M-N)) i j ∈ L^n at e
    simpa only [map_sub] using e
  have gd : ∀ i j, (g.mapMatrix M - g.mapMatrix N) i j ∈ L^n := by
    intro i j
    have e := face12_preserves_pow k σ B n n ((M-N) i j) (H i j)
    change (g.mapMatrix (M-N)) i j ∈ L^n at e
    simpa only [map_sub] using e
  have t := CoefficientJet.matrix_cocycle_leading_cancellation L n _ _ _ _ gn fn fd gd a b
  change ((f.mapMatrix M * g.mapMatrix M - f.mapMatrix N * g.mapMatrix N) -
    ((f.mapMatrix M - f.mapMatrix N) + (g.mapMatrix M - g.mapMatrix N))) a b ∈
      triplePositive σ B n^(n+1) at t
  rw [triplePositive_top, Ideal.mem_bot] at t
  change f.mapMatrix M * g.mapMatrix M = h.mapMatrix M at HM
  change f.mapMatrix N * g.mapMatrix N = h.mapMatrix N at HN
  rw [HM, HN, ← map_sub, ← map_sub, ← map_sub] at t
  let δ := (M-N) a b
  have Add : h δ = f δ + g δ := by
    simpa only [Matrix.sub_apply, Matrix.add_apply, RingHom.mapMatrix_apply, sub_eq_zero] using t
  let c := homogeneousComponent n δ
  have dep : δ - c ∈ I^(n+1) := by
    change δ - homogeneousComponent n δ ∈ CoefficientJet.varsIdeal B σ^(n+1)
    have he : δ ∈ CoefficientJet.varsIdeal B σ^n := H a b
    rw [CoefficientJet.varsIdeal_power_eq_depth] at he ⊢
    intro β hb
    rw [coeff_sub, coeff_homogeneousComponent]
    by_cases e : β.degree = n
    · rw [if_pos e, sub_self]
    · rw [if_neg e, sub_zero]
      apply he β
      omega
  have eq := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr dep
  change edgeCoordinate k σ B n 0 2 (Ideal.Quotient.mk _ δ) =
    edgeCoordinate k σ B n 0 1 (Ideal.Quotient.mk _ δ) +
      edgeCoordinate k σ B n 1 2 (Ideal.Quotient.mk _ δ) at Add
  rw [eq] at Add
  rw [etale_leading_additive_zero k σ B n hn c (homogeneousComponent_isHomogeneous _ _) Add,
    sub_zero] at dep
  exact dep

end
end GLCJet.EtalePolynomialFaces
