import GLCFaceEvaluationChain
import GLCFaceGeneratorCalculus

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex
open scoped GLCFaceEvaluationTensor TensorProduct
namespace GLCFaceEvaluationNaturality
open GLCSimplexFaces GLCFaceEvaluationTensor GLCFaceResolution GLCFaceRepresentable
open GLCFaceEvaluationRoute GLCFaceCoordinateEvaluation GLCFaceTensorDifferential
open GLCFaceGeneratorCalculus GLCFaceEvaluationChainAssembly GLCFaceEvaluationChain
open GLCFaceEvaluationSupport GLCFaceEvaluationRead GLCFaceTensorEvaluationRead
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns
local notation "up" => ComplexShape.up ℕ
variable {A : Type u} [CommRing A]
variable (X : Faces ⥤ CochainComplex (ModuleCat.{u} A) ℕ)
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up) (S : Fits X K)
local notation "T" => K.total up

theorem coord_natural {i j : Faces} (f : i ⟶ j) (p q n : ℕ) (h : p+q=n) :
    ((T).X n ◁ ((chains A).map f).f p) ≫ evaluateCoordinate X K S.identify p q n h j =
      evaluateCoordinate X K S.identify p q n h i ≫ (X.map f).f q := by
  refine ext_on_generator (A := A) (P := (show Type from level p ⟶ i))
    (U := (T).X n) (V := (X.obj j).X q) _ _ ?_
  intro t α
  change evaluateCoordinate X K S.identify p q n h j
    (((T).X n ◁ ((chains A).map f).f p) (t ⊗ₜ[A] Finsupp.single α (1 : A))) =
      (X.map f).f q (evaluateCoordinate X K S.identify p q n h i
        (t ⊗ₜ[A] Finsupp.single α (1 : A)))
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
  change evaluateCoordinate X K S.identify p q n h j
    (t ⊗ₜ[A] post A (level p) f (Finsupp.single α (1 : A))) = _
  rw [post_single]
  exact evaluateCoordinate_post X K S.identify p q n h f α 1 t

theorem face_map_transport {i j : Faces} (f : i ⟶ j) (p : ℕ) :
    (faceAt (A := A) i p).inv ≫ ((simplexFamily (A := A)).map f).f (-(p : ℤ)) =
      ((chains A).map f).f p ≫ (faceAt (A := A) j p).inv := by
  have h := extendMap_f ((chains A).map f) upLE
    (i := p) (i' := -(p : ℤ)) (by simp [upLE, ComplexShape.embeddingUpIntLE])
  change (faceAt (A := A) i p).inv ≫ (extendMap ((chains A).map f) upLE).f (-(p : ℤ)) = _
  change (extendMap ((chains A).map f) upLE).f (-(p : ℤ)) =
    (faceAt (A := A) i p).hom ≫ ((chains A).map f).f p ≫ (faceAt (A := A) j p).inv at h
  rw [h, Iso.inv_hom_id_assoc]

theorem middle_incl_map {i j : Faces} (f : i ⟶ j) (n p : ℕ) (k : ℤ)
    (h : (n : ℤ)+ -(p : ℤ)=k) :
    incl T i n p k h ≫ ((middleFamily T).map f).f k =
      ((T).X n ◁ ((chains A).map f).f p) ≫ incl T j n p k h := by
  simp only [incl]
  rw [Category.assoc]
  let c := ComplexShape.up ℤ
  let G := ((curriedTensor (ModuleCat.{u} A)).mapBifunctorHomologicalComplex c c).obj (base T)
  change _ ≫ ((G.obj (simplices (A := A) i)).ιTotal c (n : ℤ) (-(p : ℤ)) k h ≫
    (HomologicalComplex₂.total.map (G.map ((simplexFamily (A := A)).map f)) c).f k) = _
  rw [HomologicalComplex₂.ιTotal_map]
  change _ ≫ (((base T).X (n : ℤ) ◁ ((simplexFamily (A := A)).map f).f (-(p : ℤ))) ≫ _) = _
  simp only [← Category.assoc, ← id_tensorHom, ← tensor_comp, Category.comp_id,
    Category.id_comp, face_map_transport]
  rfl

theorem base_map_transport {i j : Faces} (f : i ⟶ j) (q : ℕ) :
    (baseAt (X.obj i) q).inv ≫ (extendMap (X.map f) upGE).f (q : ℤ) =
      (X.map f).f q ≫ (baseAt (X.obj j) q).inv := by
  have h := extendMap_f (X.map f) upGE (i := q) (i' := (q : ℤ))
    (by simp [upGE, ComplexShape.embeddingUpIntGE])
  change (extendMap (X.map f) upGE).f (q : ℤ) =
    (baseAt (X.obj i) q).hom ≫ (X.map f).f q ≫ (baseAt (X.obj j) q).inv at h
  rw [h, Iso.inv_hom_id_assoc]

theorem degree_natural_supported {i j : Faces} (f : i ⟶ j) (n p : ℕ) (k : ℤ)
    (h : (n : ℤ)+ -(p : ℤ)=k) :
    incl T i n p k h ≫ ((middleFamily T).map f).f k ≫ evaluateDegree X K S.identify j k =
      incl T i n p k h ≫ evaluateDegree X K S.identify i k ≫ (extendMap (X.map f) upGE).f k := by
  by_cases hk : 0≤k
  · obtain ⟨q,rfl⟩ : ∃ q : ℕ, k=(q : ℤ) := ⟨k.toNat,(Int.toNat_of_nonneg hk).symm⟩
    have hq : p+q=n := by omega
    conv_lhs => rw [← Category.assoc, middle_incl_map]
    rw [Category.assoc, evaluate_incl X K S.identify j n p q hq, ← Category.assoc, coord_natural,
      ← Category.assoc, evaluate_incl X K S.identify i n p q hq]
    simp only [Category.assoc, base_map_transport X f q]
  · simp only [evaluateDegree_negative X K S.identify _ k (by omega), zero_comp, comp_zero]

theorem evaluate_natural {i j : Faces} (f : i ⟶ j) :
    (middleFamily T).map f ≫ evaluate X K S j =
      evaluate X K S i ≫ extendMap (X.map f) upGE := by
  apply HomologicalComplex.hom_ext
  intro k
  apply mapBifunctor.hom_ext
  intro r s h
  change r+s=k at h
  by_cases hr : 0≤r
  · by_cases hs : s≤0
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, r=(n : ℤ) :=
        ⟨r.toNat, (Int.toNat_of_nonneg hr).symm⟩
      obtain ⟨p, rfl⟩ : ∃ p : ℕ, s=-(p : ℤ) := by
        refine ⟨(-s).toNat, ?_⟩
        have := Int.toNat_of_nonneg (show 0 ≤ -s by omega)
        omega
      let e := MonoidalCategory.tensorIso (baseAt T n) (faceAt (A := A) i p)
      apply (cancel_epi e.inv).mp
      simpa only [incl, Category.assoc] using degree_natural_supported X K S f n p k h
    · exact (tensor_zero_right (simplices_positive (A := A) i s (by omega))).eq_of_src _ _
  · exact (tensor_zero_left (base_negative T r (by omega))).eq_of_src _ _

def evaluationNatTrans : middleFamily T ⟶ X ⋙ upGE.extendFunctor (ModuleCat.{u} A) where
  app i := evaluate X K S i
  naturality _ _ f := evaluate_natural X K S f

end
end GLCFaceEvaluationNaturality
