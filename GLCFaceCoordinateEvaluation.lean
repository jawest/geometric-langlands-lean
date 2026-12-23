import GLCFaceRepresentable
import GLCEvaluationSign
import GLCFaceEvaluationTensor
import GLCAmitsurTotalCone
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-! Signed coordinate evaluators on actual total summands and free simplex generators. -/
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct GLCFaceEvaluationTensor
namespace GLCFaceCoordinateEvaluation
open GLCSimplexFaces GLCFaceRepresentable GLCFirstQuadrantCoordinates
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable {A : Type u} [CommRing A]
local notation "up" => ComplexShape.up ℕ
variable (X : Faces ⥤ CochainComplex (ModuleCat.{u} A) ℕ)

def linearAction (p q : ℕ) (i : Faces) :
    (free A (level p) i) →ₗ[A]
      (((X.obj (level p)).X q) →ₗ[A] ((X.obj i).X q)) :=
  Finsupp.linearCombination A (fun α : level p ⟶ i => ((X.map α).f q).hom)

theorem linearAction_single (p q : ℕ) (i : Faces) (α : level p ⟶ i)
    (a : A) (x : (X.obj (level p)).X q) :
    linearAction X p q i (Finsupp.single α a) x = a • (X.map α).f q x := by
  exact congrArg (fun f : ((X.obj (level p)).X q) →ₗ[A] ((X.obj i).X q) => f x)
    (Finsupp.linearCombination_single A
      (v := fun α : level p ⟶ i => ((X.map α).f q).hom) a α)

def tensorAction (p q : ℕ) (i : Faces) :
    (X.obj (level p)).X q ⊗ free A (level p) i ⟶ (X.obj i).X q :=
  ModuleCat.ofHom (TensorProduct.lift (linearAction X p q i).flip)

theorem tensorAction_single (p q : ℕ) (i : Faces) (α : level p ⟶ i)
    (a : A) (x : (X.obj (level p)).X q) :
    tensorAction X p q i (x ⊗ₜ[A] Finsupp.single α a) = a • (X.map α).f q x := by
  exact linearAction_single X p q i α a x

variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up)
variable (identify : ∀ p, K.X p ≅ X.obj (level p))

def evaluateCoordinate (p q n : ℕ) (h : p+q=n) (i : Faces) :
    (K.total up).X n ⊗ free A (level p) i ⟶ (X.obj i).X q :=
  GLCEvaluationSign.sign n p •
    ((project K p q n h ≫ (identify p).hom.f q) ▷ free A (level p) i ≫
      tensorAction X p q i)

theorem evaluateCoordinate_single (p q n : ℕ) (h : p+q=n) (i : Faces)
    (α : level p ⟶ i) (a : A) (t : (K.total up).X n) :
    evaluateCoordinate X K identify p q n h i (t ⊗ₜ[A] Finsupp.single α a) =
      GLCEvaluationSign.sign n p • (a • (X.map α).f q
        ((identify p).hom.f q (project K p q n h t))) := by
  change GLCEvaluationSign.sign n p • tensorAction X p q i
    (((project K p q n h ≫ (identify p).hom.f q) ▷ free A (level p) i)
      (t ⊗ₜ[A] Finsupp.single α a)) = _
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply, tensorAction_single]
  rfl

/-- Reindexing a generator forward in the target simplex commutes with
its signed coordinate evaluation. -/
theorem evaluateCoordinate_post (p q n : ℕ) (h : p+q=n)
    {i j : Faces} (f : i ⟶ j) (α : level p ⟶ i) (a : A) (t : (K.total up).X n) :
    evaluateCoordinate X K identify p q n h j (t ⊗ₜ[A] Finsupp.single (α ≫ f) a) =
      (X.map f).f q (evaluateCoordinate X K identify p q n h i
        (t ⊗ₜ[A] Finsupp.single α a)) := by
  rw [evaluateCoordinate_single, evaluateCoordinate_single, Functor.map_comp]
  change GLCEvaluationSign.sign n p • (a • (X.map f).f q ((X.map α).f q _)) =
    ((X.map f).f q).hom (GLCEvaluationSign.sign n p • (a • (X.map α).f q _))
  rw [map_zsmul, map_smul]

/-- The evaluator on one genuine integer-graded tensor summand.  The
target index is nonnegative here; the negative-source crossing has to be
checked separately when assembling the chain map. -/
def integerSummand (p q n : ℕ) (h : p+q=n) (i : Faces) :
    (GLCFaceEvaluationTensor.base (K.total up)).X (n : ℤ) ⊗
      (GLCFaceEvaluationTensor.simplices (A := A) i).X (-(p : ℤ)) ⟶
        (GLCFaceEvaluationTensor.base (X.obj i)).X (q : ℤ) :=
  MonoidalCategory.tensorHom
    (HomologicalComplex.extendXIso (K.total up) GLCFaceEvaluationTensor.upGE
    (i := n) (by simp [GLCFaceEvaluationTensor.upGE, ComplexShape.embeddingUpIntGE])).hom
      (HomologicalComplex.extendXIso ((GLCFaceResolution.chains A).obj i) GLCFaceEvaluationTensor.upLE
        (i := p) (by simp [GLCFaceEvaluationTensor.upLE, ComplexShape.embeddingUpIntLE])).hom ≫
    evaluateCoordinate X K identify p q n h i ≫
      (HomologicalComplex.extendXIso (X.obj i) GLCFaceEvaluationTensor.upGE
        (i := q) (by simp [GLCFaceEvaluationTensor.upGE, ComplexShape.embeddingUpIntGE])).inv

/-- Specify the degree map on every integer bidegree. Unsupported source
summands and negative target degrees map by the actual zero morphism. -/
def allSummands (i : Faces) (r s k : ℤ) (hrs : r+s=k) :
    (GLCFaceEvaluationTensor.base (K.total up)).X r ⊗
      (GLCFaceEvaluationTensor.simplices (A := A) i).X s ⟶
        (GLCFaceEvaluationTensor.base (X.obj i)).X k := by
  by_cases hr : 0 ≤ r
  · by_cases hs : s ≤ 0
    · by_cases hk : 0 ≤ k
      · let n := r.toNat
        let p := (-s).toNat
        let q := k.toNat
        have hn : (n : ℤ)=r := Int.toNat_of_nonneg hr
        have hp : -(p : ℤ)=s := by
          have := Int.toNat_of_nonneg (show 0 ≤ -s by omega)
          change (p : ℤ) = -s at this
          omega
        have hq : (q : ℤ)=k := Int.toNat_of_nonneg hk
        have h : p+q=n := by omega
        rw [← hn, ← hp, ← hq]
        exact integerSummand X K identify p q n h i
      · exact 0
    · exact 0
  · exact 0

/-- The graded maps out of the real tensor total. This is not yet a
chain map: the signed differential comparison is a separate obligation. -/
def evaluateDegree (i : Faces) (k : ℤ) :
    (GLCFaceEvaluationTensor.middle (K.total up) i).X k ⟶
      (GLCFaceEvaluationTensor.base (X.obj i)).X k :=
  HomologicalComplex.mapBifunctorDesc
    (K₁ := GLCFaceEvaluationTensor.base (K.total up))
    (K₂ := GLCFaceEvaluationTensor.simplices (A := A) i)
    (F := curriedTensor (ModuleCat.{u} A)) (c := ComplexShape.up ℤ)
    (fun r s h => allSummands X K identify i r s k h)

theorem evaluateDegree_read (i : Faces) (r s k : ℤ) (h : r+s=k) :
    HomologicalComplex.ιTensorObj (GLCFaceEvaluationTensor.base (K.total up))
      (GLCFaceEvaluationTensor.simplices (A := A) i) r s k h ≫
      evaluateDegree X K identify i k = allSummands X K identify i r s k h :=
  HomologicalComplex.ι_mapBifunctorDesc _ _ _ _

theorem allSummands_negative (i : Faces) (r s k : ℤ) (h : r+s=k) (hk : k<0) :
    allSummands X K identify i r s k h = 0 := by
  unfold allSummands
  split <;> try rfl
  split <;> try rfl
  split <;> first | omega | rfl

/-- Evaluation on the identity edge reads minus the nonzero input in
column one and total degree one, independently of the chosen comparison. -/
theorem edge_identity_sign (x : (X.obj (level 1)).X 0) :
    evaluateCoordinate X K identify 1 0 1 rfl (level 1)
      ((K.ιTotal up 1 0 1 rfl ((identify 1).inv.f 0 x)) ⊗ₜ[A]
        Finsupp.single (𝟙 (level 1)) (1 : A)) = -x := by
  rw [evaluateCoordinate_single, GLCEvaluationSign.edge_sign, one_smul,
    neg_one_zsmul, CategoryTheory.Functor.map_id, HomologicalComplex.id_f]
  have hi : (project K 1 0 1 rfl)
      (K.ιTotal up 1 0 1 rfl ((identify 1).inv.f 0 x)) = (identify 1).inv.f 0 x :=
    GLCAmitsurAugmentation.apply_comp_id (ι_project K 1 0 1 rfl) _
  rw [hi]
  have hx : (identify 1).hom.f 0 ((identify 1).inv.f 0 x) = x :=
    GLCAmitsurAugmentation.apply_comp_id
      (congrArg (fun f : X.obj (level 1) ⟶ X.obj (level 1) => f.f 0)
        (identify 1).inv_hom_id) x
  rw [hx]
  all_goals rfl

end
end GLCFaceCoordinateEvaluation
