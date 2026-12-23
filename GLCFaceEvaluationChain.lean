import GLCFaceEvaluationCochain
import GLCFaceEvaluationChainAssembly

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped GLCFaceEvaluationTensor
namespace GLCFaceEvaluationChain
open GLCSimplexFaces GLCFaceEvaluationTensor GLCFaceEvaluationRoute GLCFaceEvaluationCochain
open GLCFaceEvaluationChainAssembly GLCFaceTensorDifferential
open GLCFaceCoordinateEvaluation GLCFaceTensorEvaluationRead GLCFaceEvaluationRead
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns
local notation "up" => ComplexShape.up ℕ
variable {A : Type u} [CommRing A]
variable (X : Faces ⥤ CochainComplex (ModuleCat.{u} A) ℕ)
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up) (S : Fits X K)
variable (i : Faces)
local notation "T" => K.total up

theorem commute_vertex (n : ℕ) :
    incl T i n 0 (n : ℤ) (by omega) ≫ evaluateDegree X K S.identify i (n : ℤ) ≫
      (base (X.obj i)).d (n : ℤ) ((n : ℤ)+1) =
    incl T i n 0 (n : ℤ) (by omega) ≫ (middle T i).d (n : ℤ) ((n : ℤ)+1) ≫
      evaluateDegree X K S.identify i ((n : ℤ)+1) := by
  have e₁ := evaluate_incl X K S.identify i (n+1) 0 (n+1) (by omega)
  have hd := base_d_transport (X.obj i) n
  simp only [Int.natCast_succ] at e₁ hd
  rw [← Category.assoc, evaluate_incl X K S.identify i n 0 n (by omega),
    Category.assoc, hd]
  conv_rhs => rw [← Category.assoc, differential_at_vertex]
  rw [Category.assoc, e₁, ← Category.assoc, vertex_move, Category.assoc]

theorem commute_interior (p q n : ℕ) (h : p+q+1=n) :
    incl T i n (p+1) (q : ℤ) (by omega) ≫ evaluateDegree X K S.identify i (q : ℤ) ≫
      (base (X.obj i)).d (q : ℤ) ((q : ℤ)+1) =
    incl T i n (p+1) (q : ℤ) (by omega) ≫ (middle T i).d (q : ℤ) ((q : ℤ)+1) ≫
      evaluateDegree X K S.identify i ((q : ℤ)+1) := by
  have e₁ := evaluate_incl X K S.identify i (n+1) (p+1) (q+1) (by omega)
  have e₂ := evaluate_incl X K S.identify i n p (q+1) (by omega)
  have hd := base_d_transport (X.obj i) q
  simp only [Int.natCast_succ] at e₁ e₂ hd
  rw [← Category.assoc, evaluate_incl X K S.identify i n (p+1) q (by omega),
    Category.assoc, hd]
  conv_rhs => rw [← Category.assoc, differential_on_nat]
  rw [Preadditive.add_comp, Linear.units_smul_comp]
  simp only [Category.assoc, e₁, e₂]
  rw [← Category.assoc, interior_move X K S i p q n h]
  simp only [Preadditive.add_comp, Linear.units_smul_comp, Category.assoc]

theorem commute_bottom (n : ℕ) :
    incl T i n (n+1) (-1) (by omega) ≫ (middle T i).d (-1) ((-1 : ℤ)+1) ≫
      evaluateDegree X K S.identify i ((-1 : ℤ)+1) = 0 := by
  have e₁ := evaluate_incl X K S.identify i (n+1) (n+1) 0 (by omega)
  have e₂ := evaluate_incl X K S.identify i n n 0 (by omega)
  rw [← Category.assoc, differential_on_nat T i n n (-1) (by omega)]
  change
    ((((T).d n (n+1) ▷ ((GLCFaceResolution.chains A).obj i).X (n+1)) ≫
        incl T i (n+1) (n+1) (↑(0 : ℕ) : ℤ) (by omega)) +
      (n : ℤ).negOnePow •
        (((T).X n ◁ ((GLCFaceResolution.chains A).obj i).d (n+1) n) ≫
          incl T i n n (↑(0 : ℕ) : ℤ) (by omega))) ≫
      evaluateDegree X K S.identify i (↑(0 : ℕ) : ℤ) = 0
  rw [Preadditive.add_comp, Linear.units_smul_comp]
  simp only [Category.assoc, e₁, e₂]
  simp only [← Category.assoc, ← Linear.units_smul_comp, ← Preadditive.add_comp]
  rw [Linear.units_smul_comp, bottom_move, zero_comp]

theorem supported_commute (n p : ℕ) (k : ℤ) (h : (n : ℤ)+ -(p : ℤ)=k) :
    incl T i n p k h ≫ evaluateDegree X K S.identify i k ≫ (base (X.obj i)).d k (k+1) =
      incl T i n p k h ≫ (middle T i).d k (k+1) ≫ evaluateDegree X K S.identify i (k+1) := by
  cases p with
  | zero =>
    have hk : k=(n : ℤ) := by omega
    subst k
    exact commute_vertex X K S i n
  | succ p =>
    by_cases hk : 0≤k
    · obtain ⟨q, rfl⟩ : ∃ q : ℕ, k=(q : ℤ) := ⟨k.toNat,(Int.toNat_of_nonneg hk).symm⟩
      exact commute_interior X K S i p q n (by omega)
    · have hz := evaluateDegree_negative X K S.identify i k (by omega)
      rw [hz, zero_comp, comp_zero]
      by_cases hk' : 0≤k+1
      · have e : k = -1 := by omega
        have en : n=p := by omega
        subst e
        subst en
        exact (commute_bottom X K S i n).symm
      · rw [evaluateDegree_negative X K S.identify i (k+1) (by omega), comp_zero, comp_zero]

/-- The graded coordinate evaluation is an actual chain map on the
integer-graded tensor total. -/
def evaluate : middle T i ⟶ base (X.obj i) :=
  assemble X K S.identify i (supported_commute X K S i)

end
end GLCFaceEvaluationChain
