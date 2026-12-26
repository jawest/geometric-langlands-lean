import GLCJetEtaleFlatTransport

/-! Intrinsic first jet in a fixed module frame, independent of the étale chart. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.ChartComparison
open ChartForms Rectangle EtalePolynomialFaces Finset
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 1450
set_option synthInstance.maxHeartbeats 210000

variable (k B : Type) [CommRing k] [CommRing B] [Algebra k B]
variable {m : Type} [Fintype m] [DecidableEq m]
local notation "W" => Ω[B⁄k]
variable (C : (m → B) →+ (Ω[B⁄k] ⊗[B] (m → B)))

/-- Coefficient a of a module-valued form. -/
def entry (a : m) : (W ⊗[B] (m → B)) →ₗ[B] W :=
  (TensorProduct.rid B W).toLinearMap.comp
    ((LinearMap.proj a : (m → B) →ₗ[B] B).lTensor W)

omit [Fintype m] [DecidableEq m] in
theorem entry_pure (a : m) (ω : W) (v : m → B) :
    entry k B a (ω ⊗ₜ[B] v) = v a • ω := rfl

/-- No polynomial algebra structure on B is used here. -/
def firstJet : Matrix m m (actualPair k B 1) :=
  1 + Matrix.of fun a b => Diagonal.cotangentInclusion k B
    (entry k B a (C (Pi.single b 1)))

section
variable [Algebra (MvPolynomial (Fin 2) k) B] [IsScalarTower k (MvPolynomial (Fin 2) k) B] [Algebra.FormallyEtale (MvPolynomial (Fin 2) k) B]
local notation "x" => coordinate k B 0
local notation "y" => coordinate k B 1
local notation "U" => coefficients k B C 0
local notation "V" => coefficients k B C 1
local notation "l" => Diagonal.left k B
local notation "r" => Diagonal.right k B

theorem intrinsic :
    firstJet k B C = 1 + ((r x - l x) • (Diagonal.left k B).mapMatrix U + (r y - l y) • (Diagonal.left k B).mapMatrix V) := by
  rw [firstJet,Diagonal.right_sub_left,Diagonal.right_sub_left]
  congr 1
  apply Matrix.ext
  intro a b
  rw [Matrix.of_apply,components k B C,map_add,entry_pure,entry_pure,
    map_add,Diagonal.cotangent_left,Diagonal.cotangent_left,frame_eq,frame_eq]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,RingHom.mapMatrix_apply,
    Matrix.map_apply,coefficients,Matrix.of_apply,mul_comm]

theorem transport_first [Algebra ℚ B] {n : ℕ} (h : 1 ≤ n) :
    (actualPairRestrict k B h).mapMatrix (Triangle.transport k B U V n) = firstJet k B C := by
  have X : Triangle.term (axis k B 0) (axis k B 1) U V 1 0 = U := OneVariable.first _ _
  have Y : Triangle.term (axis k B 0) (axis k B 1) U V 0 1 = V := OneVariable.first _ _
  have Z : Triangle.term (axis k B 0) (axis k B 1) U V 0 0 = 1 := rfl
  rw [Triangle.cut,intrinsic,Triangle.transport,Triangle.eval]
  simp only [sum_range_succ,range_zero,sum_empty,zero_add,Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero,sum_singleton,pow_zero,pow_one,mul_one,one_mul,
    one_smul,X,Y,Z,map_one]
  rfl
end

/-- Two values of Chart can coexist on the same k-algebra B. -/
structure Chart where
  alg : Algebra (MvPolynomial (Fin 2) k) B
  tower : letI := alg; IsScalarTower k (MvPolynomial (Fin 2) k) B
  etale : letI := alg; Algebra.FormallyEtale (MvPolynomial (Fin 2) k) B

variable [Algebra ℚ B]

def via (c : Chart k B) (n : ℕ) : Matrix m m (actualPair k B n) :=
  letI := c.alg
  letI := c.tower
  letI := c.etale
  Triangle.transport k B (coefficients k B C 0) (coefficients k B C 1) n

theorem properties (hc : Leibniz k B (m → B) C) (hf : GLCCurveFlat.Flat C hc)
    (c : Chart k B) (n : ℕ) :
    actualCocycle k B n (via k B C c n) ∧
    (actualPairRestrict k B (Nat.zero_le n)).mapMatrix (via k B C c n) = 1 ∧
    ∀ h : 1 ≤ n, (actualPairRestrict k B h).mapMatrix (via k B C c n) = firstJet k B C := by
  letI := c.alg
  letI := c.tower
  letI := c.etale
  exact ⟨flat_transport k B C hc hf n,Triangle.diagonal k B _ _ n,transport_first k B C⟩

theorem independent (hc : Leibniz k B (m → B) C) (hf : GLCCurveFlat.Flat C hc)
    (c c' : Chart k B) (n : ℕ) : via k B C c n = via k B C c' n := by
  obtain ⟨a,b,d⟩ := properties k B C hc hf c n
  obtain ⟨a',b',d'⟩ := properties k B C hc hf c' n
  cases n with
  | zero =>
    have e : ∀ M : Matrix m m (actualPair k B 0),
        (actualPairRestrict k B (Nat.zero_le 0)).mapMatrix M = M := by
          intro M
          ext a b
          change actualPairRestrict k B (Nat.zero_le 0) (M a b) = M a b
          obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective (M a b)
          rw [← hw]
          rfl
    rw [e] at b b'
    exact b.trans b'.symm
  | succ n =>
    letI := c.alg
    letI := c.tower
    letI := c.etale
    have h : 1 ≤ n+1 := Nat.succ_le_succ (Nat.zero_le n)
    exact actual_etale_cocycle_first_jet_unique k (Fin 2) B _ h _ _ a a' b b'
      ((d h).trans (d' h).symm)

end
end GLCJet.ChartComparison
