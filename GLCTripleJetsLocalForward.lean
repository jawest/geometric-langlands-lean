import GLCTripleJetsGenerators
import GLCJetLocalEquiv

open Algebra TensorProduct GLCJet.SecondDiagonal
namespace GLCJet.TripleChart
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 145000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2048
variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]
variable (n : ℕ) (s : A)

abbrev Jets := Three k A ⧸ totalIdeal k A ^ (n+1)
abbrev Base := LocalChart.Base A s

/-- Cache the ordinary iterated tensor-product ring instance before
elaborating the quotient, where instance search otherwise folds through
both localization and quotient notation. -/
scoped instance threeBaseCommRing : CommRing (Three k (Base A s)) := inferInstance
def q : Three k A →ₐ[k] Jets k A n := Ideal.Quotient.mkₐ k _
def x0 : A →ₐ[k] Jets k A n := (q k A n).comp (point0 k A)
def x1 : A →ₐ[k] Jets k A n := (q k A n).comp (point1 k A)
def x2 : A →ₐ[k] Jets k A n := (q k A n).comp (point2 k A)

abbrev Loc := Localization.Away (x0 k A n s)
abbrev BaseJets := Three k (Base A s) ⧸ totalIdeal k (Base A s) ^ (n+1)
def source : Jets k A n →ₐ[k] Loc k A n s := IsScalarTower.toAlgHom k (Jets k A n) _
def base : A →ₐ[k] Base A s := LocalChart.onBase k A s

def toThree : Three k A →ₐ[k] Three k (Base A s) :=
  Algebra.TensorProduct.map (base k A s) (Algebra.TensorProduct.map (base k A s) (base k A s))

theorem toThree_0 (a : A) :
    toThree k A s (point0 k A a) = point0 k (Base A s) (base k A s a) := by
  change toThree k A s (a ⊗ₜ[k] ((1 : A) ⊗ₜ[k] (1 : A))) = _
  simp [toThree, Algebra.TensorProduct.map_tmul]
  rfl
theorem toThree_1 (a : A) :
    toThree k A s (point1 k A a) = point1 k (Base A s) (base k A s a) := by
  change toThree k A s ((1 : A) ⊗ₜ[k] (a ⊗ₜ[k] (1 : A))) = _
  simp [toThree, Algebra.TensorProduct.map_tmul]
  rfl
theorem toThree_2 (a : A) :
    toThree k A s (point2 k A a) = point2 k (Base A s) (base k A s a) := by
  change toThree k A s ((1 : A) ⊗ₜ[k] ((1 : A) ⊗ₜ[k] a)) = _
  simp [toThree, Algebra.TensorProduct.map_tmul]
  rfl

theorem toThree_ideal :
    Ideal.map (toThree k A s).toRingHom (totalIdeal k A) ≤ totalIdeal k (Base A s) := by
  apply Ideal.map_le_iff_le_comap.mpr
  rw [← gen_eq_total k A, genIdeal, Ideal.span_le]
  rintro _ (⟨a,rfl⟩ | ⟨a,rfl⟩)
  · change (toThree k A s) (point1 k A a - point0 k A a) ∈ totalIdeal k (Base A s)
    rw [map_sub, toThree_1, toThree_0]
    exact gen_le_total k (Base A s) (diff1_in_gen k (Base A s) _)
  · change (toThree k A s) (point2 k A a - point0 k A a) ∈ totalIdeal k (Base A s)
    rw [map_sub, toThree_2, toThree_0]
    exact gen_le_total k (Base A s) (diff2_in_gen k (Base A s) _)

def toJets : Jets k A n →ₐ[k] BaseJets k A n s :=
  Ideal.quotientMapₐ (I := totalIdeal k A ^ (n+1)) (totalIdeal k (Base A s) ^ (n+1))
    (toThree k A s) <| Ideal.map_le_iff_le_comap.mp <| by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (toThree_ideal k A s) _

theorem toJets_q (a : Three k A) :
    toJets k A n s (q k A n a) = q k (Base A s) n (toThree k A s a) := rfl

theorem toJets_0 (a : A) :
    toJets k A n s (x0 k A n a) = x0 k (Base A s) n (base k A s a) := by
  change toJets k A n s (q k A n (point0 k A a)) = _
  rw [toJets_q, toThree_0]
  rfl

theorem toJets_1 (a : A) :
    toJets k A n s (x1 k A n a) = x1 k (Base A s) n (base k A s a) := by
  change toJets k A n s (q k A n (point1 k A a)) = _
  rw [toJets_q, toThree_1]
  rfl

theorem toJets_2 (a : A) :
    toJets k A n s (x2 k A n a) = x2 k (Base A s) n (base k A s a) := by
  change toJets k A n s (q k A n (point2 k A a)) = _
  rw [toJets_q, toThree_2]
  rfl

theorem toJets_inverts : IsUnit (toJets k A n s (x0 k A n s)) := by
  rw [toJets_0]
  exact IsUnit.map (x0 k (Base A s) n) (IsLocalization.Away.algebraMap_isUnit s)

def forward : Loc k A n s →+* BaseJets k A n s :=
  IsLocalization.Away.lift (x0 k A n s) (toJets_inverts k A n s)

theorem forward_source (a : Jets k A n) :
    forward k A n s (source k A n s a) = toJets k A n s a :=
  IsLocalization.Away.lift_eq _ _ _

end
end GLCJet.TripleChart
