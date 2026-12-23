import GLCFaceInputNaturality
import GLCFaceVertexCompare

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex
open scoped GLCFaceEvaluationTensor
namespace GLCFaceInputChainNaturality
open GLCSimplexFaces GLCFaceEvaluationTensor GLCFaceResolution GLCFaceRepresentable
open GLCFaceEvaluationRoute GLCFaceCoordinateEvaluation GLCFaceInputNaturality
open GLCFaceEvaluationRead GLCFaceEvaluationChain GLCFaceEvaluationSupport
open GLCFaceTensorDifferential GLCFaceTensorEvaluationRead GLCFaceVertexCompare
open GLCFaceEvaluationChainAssembly
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns
local notation "up" => ComplexShape.up ℕ
local notation "c" => ComplexShape.up ℤ
variable {A : Type u} [CommRing A]

def inputMap {T U : CochainComplex (ModuleCat.{u} A) ℕ} (g : T ⟶ U)
    (i : Faces) : middle T i ⟶ middle U i :=
  mapBifunctorMap (extendMap g upGE) (𝟙 (simplices (A := A) i))
    (curriedTensor (ModuleCat.{u} A)) c

theorem incl_inputMap {T U : CochainComplex (ModuleCat.{u} A) ℕ} (g : T ⟶ U)
    (i : Faces) (n p : ℕ) (k : ℤ) (h : (n : ℤ)+ -(p : ℤ)=k) :
    incl T i n p k h ≫ (inputMap g i).f k =
      (g.f n ▷ ((chains A).obj i).X p) ≫ incl U i n p k h := by
  simp only [incl, Category.assoc]
  change _ ≫ (ιMapBifunctor (base T) (simplices (A := A) i) (curriedTensor (ModuleCat.{u} A))
      c (n : ℤ) (-(p : ℤ)) k h ≫ _) = _
  rw [inputMap, ι_mapBifunctorMap]
  simp only [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp]
  change _ ≫ (((extendMap g upGE).f (n : ℤ) ▷ _) ≫ _) = _
  have htransport : (baseAt T n).inv ≫ (extendMap g upGE).f (n : ℤ) =
      g.f n ≫ (baseAt U n).inv := by
    apply (cancel_mono (baseAt U n).hom).mp
    rw [Category.assoc, extend_base_f, Iso.inv_hom_id_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  simp only [← Category.assoc, ← tensorHom_id, ← tensor_comp,
    Category.comp_id, Category.id_comp, htransport]
  rfl

variable {X Y : Faces ⥤ CochainComplex (ModuleCat.{u} A) ℕ}
variable {K L : HomologicalComplex₂ (ModuleCat.{u} A) up up}
variable (S : Fits X K) (R : Fits Y L) (f : K ⟶ L) (η : X ⟶ Y)
variable (hη : ∀ p : ℕ, f.f p ≫ (R.identify p).hom =
  (S.identify p).hom ≫ η.app (level p))
local notation "F" => HomologicalComplex₂.total.map f up

theorem target_transport {V W : CochainComplex (ModuleCat.{u} A) ℕ} (g : V ⟶ W) (n : ℕ) :
    (baseAt V n).inv ≫ (extendMap g upGE).f (n : ℤ) =
      g.f n ≫ (baseAt W n).inv := by
  apply (cancel_mono (baseAt W n).hom).mp
  rw [Category.assoc, extend_base_f, Iso.inv_hom_id_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

include hη in
theorem degree_input_supported (i : Faces) (n p : ℕ) (k : ℤ) (h : (n : ℤ)+ -(p : ℤ)=k) :
    incl (K.total up) i n p k h ≫ (inputMap F i).f k ≫ evaluateDegree Y L R.identify i k =
      incl (K.total up) i n p k h ≫ evaluateDegree X K S.identify i k ≫
        (extendMap (η.app i) upGE).f k := by
  by_cases hk : 0≤k
  · obtain ⟨q,rfl⟩ : ∃ q : ℕ, k=(q : ℤ) := ⟨k.toNat,(Int.toNat_of_nonneg hk).symm⟩
    have hq : p+q=n := by omega
    conv_lhs => rw [← Category.assoc, incl_inputMap]
    rw [Category.assoc, evaluate_incl Y L R.identify i n p q hq,
      ← Category.assoc]
    have hh : ((F).f n ▷ ((chains A).obj i).X p) ≫
        evaluateCoordinate Y L R.identify p q n hq i =
          evaluateCoordinate X K S.identify p q n hq i ≫ (η.app i).f q :=
      coord_input S R f η hη p q n hq i
    rw [hh, ← Category.assoc, evaluate_incl X K S.identify i n p q hq]
    simp only [Category.assoc, target_transport]
  · simp only [evaluateDegree_negative Y L R.identify _ k (by omega),
      evaluateDegree_negative X K S.identify _ k (by omega), zero_comp, comp_zero]

include hη in
theorem evaluate_input (i : Faces) :
    inputMap F i ≫ evaluate Y L R i = evaluate X K S i ≫ extendMap (η.app i) upGE := by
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
      let e := MonoidalCategory.tensorIso (baseAt (K.total up) n) (faceAt (A := A) i p)
      apply (cancel_epi e.inv).mp
      simpa only [incl, Category.assoc] using degree_input_supported S R f η hη i n p k h
    · exact (tensor_zero_right (simplices_positive (A := A) i s (by omega))).eq_of_src _ _
  · exact (tensor_zero_left (base_negative (K.total up) r (by omega))).eq_of_src _ _

end
end GLCFaceInputChainNaturality
