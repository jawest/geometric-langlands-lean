import GLCJetAtlasMixed

/-! The ordered product of finite duals uses actual 02 pullback and
contraction along 01 and 12. No factorials or characteristic restrictions. -/
namespace GLCJet.Atlas
open MvPolynomial MixedPairCoordinates
open MultiParts (Index indices join join_degree join_eq)
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 1500
set_option maxRecDepth 2600
attribute [local instance] triple indices

variable (k : Type u) [CommRing k] (σ : Type u) (B : Type u) [CommRing B] [Algebra k B]
variable [Algebra (MvPolynomial σ k) B] [IsScalarTower k (MvPolynomial σ k) B]
variable [Algebra.FormallyEtale (MvPolynomial σ k) B]
local notation "J" => LocalChart.Jets k B
local notation "L" => LocalChart.left k B
local notation "R" => LocalChart.right k B
local notation "E" => TripleChart.edgeJet k B

abbrev Dist (n : ℕ) := J n →ₗ[B] B

theorem dist_ext (n : ℕ) (U V : Dist k B n) (h : ∀ f, U (R n f) = V (R n f)) : U = V := by
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | tmul a b =>
    have hb : LocalChart.q k B n (TensorProduct.tmul k a b) = a • R n b := by
      rw [Algebra.smul_def]
      change _ = L n a * R n b
      rw [LocalChart.left,LocalChart.right,AlgHom.comp_apply,AlgHom.comp_apply,← map_mul]
      change LocalChart.q k B n (TensorProduct.tmul k a b) =
        LocalChart.q k B n (TensorProduct.tmul k a 1 * TensorProduct.tmul k 1 b)
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    change U (LocalChart.q k B n _) = V (LocalChart.q k B n _)
    rw [hb,map_smul,map_smul,h]

variable [DecidableEq σ] [Finite σ]

def term (n : ℕ) (d e : σ →₀ ℕ) (h : d.degree + e.degree ≤ n) (b g : B) :
    Dist k B n where
  toFun z := b * mixed k σ B n d e h (E n 0 1 (R n g) * E n 0 2 z)
  map_add' y z := by rw [map_add,mul_add,map_add,mul_add]
  map_smul' a z := by
    have he : E n 0 2 (L n a) = E n 0 1 (L n a) := by
      rw [TripleChart.edgeJet_left,TripleChart.edgeJet_left]
    have ha : a • z = L n a * z := Algebra.smul_def a z
    rw [ha,map_mul (E n 0 2),he,mul_left_comm (E n 0 1 (R n g)),mixed_scalar,
      RingHom.id_apply,smul_eq_mul,mul_left_comm b]

theorem term_eval (m n : ℕ) (d : Index σ m) (e : Index σ n) (b g f : B) :
    term k σ B (m+n) d.val e.val (Nat.add_le_add d.property e.property) b g (R (m+n) f) =
      b * read k σ B m d (R m (g * read k σ B n e (R n f))) := by
  let h := Nat.add_le_add d.property e.property
  let a : Index σ (m+n) := ⟨d.val,d.property.trans (Nat.le_add_right m n)⟩
  let c : Index σ (m+n) := ⟨e.val,e.property.trans (Nat.le_add_left n m)⟩
  have he : E (m+n) 0 2 (R (m+n) f) = E (m+n) 1 2 (R (m+n) f) := by
    rw [TripleChart.edgeJet_right,TripleChart.edgeJet_right]
  have l (p : B) : read k σ B (m+n) a (R (m+n) p) = read k σ B m d (R m p) :=
    (read_cut k σ B (Nat.le_add_right m n) d (R (m+n) p)).symm
  have r : read k σ B (m+n) c (R (m+n) f) = read k σ B n e (R n f) :=
    (read_cut k σ B (Nat.le_add_left n m) e (R (m+n) f)).symm
  change b * mixed k σ B (m+n) d.val e.val h
    (E (m+n) 0 1 (R (m+n) g) * E (m+n) 0 2 (R (m+n) f)) = _
  rw [he,successive k σ B (m+n) a c h,← map_mul,r,l]

theorem evaluate (n : ℕ) (U : Dist k B n) (f : B) :
    (∑ d : Index σ n, U (word k σ B n d.val) * read k σ B n d (R n f)) = U (R n f) := by
  conv_rhs => rw [← expand k σ B n (R n f),map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_smul,smul_eq_mul,mul_comm]

def compose (m n : ℕ) (U : Dist k B m) (V : Dist k B n) : Dist k B (m+n) :=
  ∑ d : Index σ m, ∑ e : Index σ n,
    term k σ B (m+n) d.val e.val (Nat.add_le_add d.property e.property)
      (U (word k σ B m d.val)) (V (word k σ B n e.val))

theorem compose_eval (m n : ℕ) (U : Dist k B m) (V : Dist k B n) (f : B) :
    compose k σ B m n U V (R (m+n) f) = U (R m (V (R n f))) := by
  rw [compose,LinearMap.sum_apply,← evaluate k σ B m U]
  apply Finset.sum_congr rfl
  intro d _
  rw [LinearMap.sum_apply,← evaluate k σ B n V f,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  exact term_eval k σ B m n d e _ _ f

theorem weighted (m n : ℕ) (d : Index σ m) (e : Index σ n) (b g : B) :
    compose k σ B m n (b • (basis k σ B m).dualBasis d) (g • (basis k σ B n).dualBasis e) =
      term k σ B (m+n) d.val e.val (Nat.add_le_add d.property e.property) b g := by
  apply dist_ext
  intro f
  rw [compose_eval,term_eval k σ B m n d e,LinearMap.smul_apply,LinearMap.smul_apply,dual_apply,dual_apply,
    smul_eq_mul,smul_eq_mul]

/-- The two coordinate expansions agree as left-linear forms on all jets. -/
theorem independent (τ : Type u) [DecidableEq τ] [Finite τ]
    [Algebra (MvPolynomial τ k) B] [IsScalarTower k (MvPolynomial τ k) B]
    [Algebra.FormallyEtale (MvPolynomial τ k) B]
    (m n : ℕ) (U : Dist k B m) (V : Dist k B n) :
    compose k σ B m n U V = compose k τ B m n U V := by
  apply dist_ext
  intro f
  rw [compose_eval,compose_eval]

end
end GLCJet.Atlas
