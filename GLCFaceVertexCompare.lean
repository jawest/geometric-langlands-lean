import GLCFaceAugmentCoordinate
import GLCFaceEvaluationNaturality

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex
open scoped GLCFaceEvaluationTensor TensorProduct
namespace GLCFaceVertexCompare
open GLCSimplexFaces GLCFaceResolution GLCFaceEvaluationTensor GLCFaceTensorDifferential
open GLCFaceEvaluationRoute GLCFaceCoordinateEvaluation GLCFaceEvaluationChain
open GLCFaceTensorEvaluationRead GLCFaceTensorAugment GLCFaceAugmentCoordinate
open GLCFaceEvaluationChainAssembly GLCFaceEvaluationSupport GLCFaceGeneratorCalculus
open GLCFirstQuadrantCoordinates GLCFaceVertex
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

def vertexEdge : T ⟶ X.obj (level 0) := edge K ≫ (S.identify 0).hom

theorem extend_base_f {U V : CochainComplex (ModuleCat.{u} A) ℕ} (f : U ⟶ V) (n : ℕ) :
    (extendMap f upGE).f (n : ℤ) ≫ (baseAt V n).hom =
      (baseAt U n).hom ≫ f.f n := by
  have hh := extendMap_f f upGE (i := n) (i' := (n : ℤ))
    (by simp [upGE, ComplexShape.embeddingUpIntGE])
  change (extendMap f upGE).f (n : ℤ) =
    (baseAt U n).hom ≫ f.f n ≫ (baseAt V n).inv at hh
  rw [hh, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem vertex_coordinate (n : ℕ) :
    evaluateCoordinate X K S.identify 0 n n (Nat.zero_add _) (level 0) =
      ((T).X n ◁ sumVertices A (level 0)) ≫ (ρ_ ((T).X n)).hom ≫ (vertexEdge X K S).f n := by
  refine ext_on_generator (A := A) (P := (show Type from level 0 ⟶ level 0))
    (U := (T).X n) (V := (X.obj (level 0)).X n) _ _ ?_
  intro t α
  rw [vertex_identity α]
  trans (S.identify 0).hom.f n (project K 0 n n (Nat.zero_add _) t)
  · simpa only [GLCEvaluationSign.sign, one_zsmul, one_smul, CategoryTheory.Functor.map_id,
      HomologicalComplex.id_f, ModuleCat.id_apply] using
      (evaluateCoordinate_single X K S.identify 0 n n (Nat.zero_add _) (level 0)
        (𝟙 (level 0)) (1 : A) t)
  · change (S.identify 0).hom.f n (project K 0 n n (Nat.zero_add _) t) =
    (vertexEdge X K S).f n ((ρ_ ((T).X n)).hom
      (((T).X n ◁ sumVertices A (level 0)) (t ⊗ₜ[A] Finsupp.single (𝟙 (level 0)) (1 : A))))
    rw [ModuleCat.MonoidalCategory.whiskerLeft_apply, sumVertices_single,
      ModuleCat.MonoidalCategory.rightUnitor_hom_apply, one_smul]
    rfl

/-- At the vertex, the actual evaluation agrees with the already checked
column-zero edge after the natural tensor augmentation. -/
theorem evaluation_vertex :
    evaluate X K S (level 0) =
      middleAugment A T (level 0) ≫ extendMap (vertexEdge X K S) upGE := by
  apply HomologicalComplex.hom_ext
  intro k
  apply mapBifunctor.hom_ext
  intro r s hrsk
  change r+s=k at hrsk
  by_cases hr : 0≤r
  · by_cases hs : s≤0
    · obtain ⟨n,rfl⟩ : ∃ n : ℕ, r=(n : ℤ) := ⟨r.toNat,(Int.toNat_of_nonneg hr).symm⟩
      obtain ⟨p,rfl⟩ : ∃ p : ℕ, s=-(p : ℤ) := by
        refine ⟨(-s).toNat,?_⟩
        have := Int.toNat_of_nonneg (show 0 ≤ -s by omega)
        omega
      let e := MonoidalCategory.tensorIso (baseAt T n) (faceAt (A := A) (level 0) p)
      apply (cancel_epi e.inv).mp
      change incl T (level 0) n p k hrsk ≫ (evaluate X K S (level 0)).f k =
        incl T (level 0) n p k hrsk ≫ (middleAugment A T (level 0)).f k ≫
          (extendMap (vertexEdge X K S) upGE).f k
      cases p with
      | zero =>
        have hk : k=(n : ℤ) := by omega
        subst hk
        apply (cancel_mono (baseAt (X.obj (level 0)) n).hom).mp
        change (incl T (level 0) n 0 (n : ℤ) (by omega) ≫
            evaluateDegree X K S.identify (level 0) (n : ℤ)) ≫ (baseAt (X.obj (level 0)) n).hom =
          (incl T (level 0) n 0 (n : ℤ) (by omega) ≫ (middleAugment A T (level 0)).f (n : ℤ) ≫
            (extendMap (vertexEdge X K S) upGE).f (n : ℤ)) ≫ (baseAt (X.obj (level 0)) n).hom
        rw [evaluate_incl X K S.identify (level 0) n 0 n (by omega),
          Category.assoc, Iso.inv_hom_id, Category.comp_id, vertex_coordinate]
        simp only [Category.assoc, extend_base_f]
        conv_rhs => rw [reassoc_of% (middleAugment_zero_read A T (level 0) n)]
      | succ p =>
        exact (tensor_zero_right (positive_isZero A p)).eq_of_src _ _
    · exact (tensor_zero_right (simplices_positive (A := A) (level 0) s (by omega))).eq_of_src _ _
  · exact (tensor_zero_left (base_negative T r (by omega))).eq_of_src _ _

end
end GLCFaceVertexCompare
