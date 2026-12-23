import GLCFaceEvaluationTensor
import Mathlib.CategoryTheory.Monoidal.Preadditive

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex
open scoped GLCFaceEvaluationTensor
namespace GLCFaceTensorDifferential
open GLCSimplexFaces GLCFaceEvaluationTensor GLCFaceResolution
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable {A : Type u} [CommRing A]
variable (T : CochainComplex (ModuleCat.{u} A) ℕ) (i : Faces)

def baseAt (n : ℕ) : (base T).X (n : ℤ) ≅ T.X n :=
  extendXIso T upGE (i := n) (by simp [upGE, ComplexShape.embeddingUpIntGE])

def faceAt (p : ℕ) : (simplices (A := A) i).X (-(p : ℤ)) ≅ ((chains A).obj i).X p :=
  extendXIso ((chains A).obj i) upLE (i := p) (by simp [upLE, ComplexShape.embeddingUpIntLE])

def incl (n p : ℕ) (k : ℤ) (h : (n : ℤ) + -(p : ℤ) = k) :
    T.X n ⊗ ((chains A).obj i).X p ⟶ (middle T i).X k :=
  MonoidalCategory.tensorHom (baseAt T n).inv (faceAt (A := A) i p).inv ≫
    ιTensorObj (base T) (simplices (A := A) i) (n : ℤ) (-(p : ℤ)) k h

theorem base_d (n : ℕ) :
    (base T).d (n : ℤ) (↑(n+1) : ℤ) =
      (baseAt T n).hom ≫ T.d n (n+1) ≫ (baseAt T (n+1)).inv :=
  extend_d_eq T upGE _ _

theorem face_d (p : ℕ) :
    (simplices (A := A) i).d (-(↑(p+1) : ℤ)) (-(p : ℤ)) =
      (faceAt (A := A) i (p+1)).hom ≫ ((chains A).obj i).d (p+1) p ≫ (faceAt (A := A) i p).inv :=
  extend_d_eq ((chains A).obj i) upLE _ _

theorem face_d_zero :
    (simplices (A := A) i).d 0 1 = 0 :=
  extend_d_from_eq_zero ((chains A).obj i) upLE 0 1 0 rfl (by decide)

theorem differential_inclusion_explicit (r s k r' s' : ℤ) (h : r+s=k)
    (hr : (ComplexShape.up ℤ).Rel r r') (hs : (ComplexShape.up ℤ).Rel s s')
    (h₁ : r'+s=k+1) (h₂ : r+s'=k+1) :
    ιTensorObj (base T) (simplices (A := A) i) r s k h ≫ (middle T i).d k (k+1) =
      ((base T).d r r' ▷ (simplices (A := A) i).X s) ≫
        ιTensorObj (base T) (simplices (A := A) i) r' s (k+1) h₁ +
      r.negOnePow •
        (((base T).X r ◁ (simplices (A := A) i).d s s') ≫
          ιTensorObj (base T) (simplices (A := A) i) r s' (k+1) h₂) := by
  let F := curriedTensor (ModuleCat.{u} A)
  let c := ComplexShape.up ℤ
  change _ ≫ (mapBifunctor (base T) (simplices (A := A) i) F c).d k (k+1) = _
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq _ _ _ _ hr s (k+1) h₁,
    mapBifunctor.d₂_eq _ _ _ _ r hs (k+1) h₂]
  change (1 : ℤˣ) • _ + r.negOnePow • _ = _
  rw [one_smul]
  rfl

theorem differential_inclusion (r s k : ℤ) (h : r+s=k) :
    ιTensorObj (base T) (simplices (A := A) i) r s k h ≫ (middle T i).d k (k+1) =
      ((base T).d r (r+1) ▷ (simplices (A := A) i).X s) ≫
        ιTensorObj (base T) (simplices (A := A) i) (r+1) s (k+1) (by omega) +
      r.negOnePow •
        (((base T).X r ◁ (simplices (A := A) i).d s (s+1)) ≫
          ιTensorObj (base T) (simplices (A := A) i) r (s+1) (k+1) (by omega)) :=
  differential_inclusion_explicit T i r s k (r+1) (s+1) h rfl rfl (by omega) (by omega)

theorem base_d_transport (n : ℕ) :
    (baseAt T n).inv ≫ (base T).d (n : ℤ) (↑(n+1) : ℤ) =
      T.d n (n+1) ≫ (baseAt T (n+1)).inv := by
  rw [base_d, Iso.inv_hom_id_assoc]

theorem face_d_transport (p : ℕ) :
    (faceAt (A := A) i (p+1)).inv ≫ (simplices (A := A) i).d (-(↑(p+1) : ℤ)) (-(p : ℤ)) =
      ((chains A).obj i).d (p+1) p ≫ (faceAt (A := A) i p).inv := by
  rw [face_d, Iso.inv_hom_id_assoc]

theorem differential_on_nat (n p : ℕ) (k : ℤ)
    (h : (n : ℤ) + -(↑(p+1) : ℤ) = k) :
    incl T i n (p+1) k h ≫ (middle T i).d k (k+1) =
      (T.d n (n+1) ▷ ((chains A).obj i).X (p+1)) ≫ incl T i (n+1) (p+1) (k+1) (by omega) +
        (n : ℤ).negOnePow •
          ((T.X n ◁ ((chains A).obj i).d (p+1) p) ≫ incl T i n p (k+1) (by omega)) := by
  simp only [incl]
  have hr : (ComplexShape.up ℤ).Rel (n : ℤ) (↑(n+1) : ℤ) := by
    change (n : ℤ)+1=↑(n+1); omega
  have hs : (ComplexShape.up ℤ).Rel (-(↑(p+1) : ℤ)) (-(p : ℤ)) := by
    change -(↑(p+1) : ℤ)+1=-(p : ℤ); omega
  rw [Category.assoc, differential_inclusion_explicit T i _ _ _ _ _ h hr hs (by omega) (by omega),
    Preadditive.comp_add, Linear.comp_units_smul]
  simp only [← Category.assoc, ← tensorHom_id, ← id_tensorHom, ← tensor_comp,
    Category.comp_id, Category.id_comp, base_d_transport, face_d_transport]

theorem differential_at_vertex (n : ℕ) :
    incl T i n 0 (n : ℤ) (by omega) ≫ (middle T i).d (n : ℤ) ((n : ℤ)+1) =
      (T.d n (n+1) ▷ ((chains A).obj i).X 0) ≫ incl T i (n+1) 0 ((n : ℤ)+1) (by omega) := by
  simp only [incl]
  have hr : (ComplexShape.up ℤ).Rel (n : ℤ) (↑(n+1) : ℤ) := by
    change (n : ℤ)+1=↑(n+1); omega
  have hs : (ComplexShape.up ℤ).Rel (-(↑(0 : ℕ) : ℤ)) 1 := by decide
  rw [Category.assoc, differential_inclusion_explicit T i _ _ _ _ _ (by omega) hr hs
    (by omega) (by omega)]
  have hz : (simplices (A := A) i).d (-(↑(0 : ℕ) : ℤ)) 1 = 0 :=
    face_d_zero (A := A) i
  simp only [hz, MonoidalPreadditive.whiskerLeft_zero, zero_comp, smul_zero, add_zero]
  simp only [← Category.assoc, ← tensorHom_id, ← tensor_comp,
    Category.comp_id, Category.id_comp, base_d_transport]

end
end GLCFaceTensorDifferential
