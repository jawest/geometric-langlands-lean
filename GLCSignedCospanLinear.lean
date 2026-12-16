import GLCCospanSweep
import GLCSignedSpanLinear

/-! # Additive postcomposition in each degree of the actual simplicial mapping modules -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex Preadditive
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.SignedCospan
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule PathExtension EndpointPath
open FiberCone FiberCone.Cospan FiberCone.Cospan.Terminal
open ConeTrack (sumFilm lower upper glue glue_triangles)
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G Z : CochainComplex A ℤ}

abbrev M (X : CochainComplex A ℤ) := mappingModule k T X
abbrev res (f : F ⟶ G) (t : SimplexCategoryᵒᵖ) := ((FiberCone.push k T f).app t).hom

theorem res_comp (f : F ⟶ G) (g : G ⟶ Z) (t : SimplexCategoryᵒᵖ) (x : (M k T F).obj t) :
    res k T (f ≫ g) t x = res k T g t (res k T f t x) := by
  have e : FiberCone.push k T (f ≫ g) = FiberCone.push k T f ≫ FiberCone.push k T g := by
    rw [push_eq,push_eq,push_eq,postcompose_comp,Functor.map_comp,Functor.map_comp]
  exact congrArg (fun p => ModuleCat.Hom.hom p x) (NatTrans.congr_app e t)

theorem res_id (t : SimplexCategoryᵒᵖ) (x : (M k T F).obj t) : res k T (𝟙 F) t x = x := by
  have e : FiberCone.push k T (𝟙 F) = 𝟙 _ := by
    rw [push_eq,postcompose_id,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
    rfl
  exact congrArg (fun p => ModuleCat.Hom.hom p x) (NatTrans.congr_app e t)

theorem res_unit (f : F ⟶ G) (t : SimplexCategoryᵒᵖ) (x : (M k T F).obj t) :
    ((mappingSSetEnrichment k).comp T F G).app t
      (x,(mappingUnitEquiv k F G f).app t PUnit.unit) = res k T f t x :=
  congrFun (NatTrans.congr_app (postcomposition k T f) t) x

theorem res_add (a b : F ⟶ G) (t : SimplexCategoryᵒᵖ) (x : (M k T F).obj t) :
    res k T (a+b) t x = res k T a t x + res k T b t x := by
  rw [← res_unit,← res_unit,← res_unit,SignedSpan.unit_add]
  change composeSimplex k T F G (n := t.unop.len) (_ + _) x =
    composeSimplex k T F G (n := t.unop.len) _ x + composeSimplex k T F G (n := t.unop.len) _ x
  rw [composeSimplex,TensorProduct.add_tmul,map_add]
  rfl

theorem res_zero (t : SimplexCategoryᵒᵖ) (x : (M k T F).obj t) :
    res k T (0 : F ⟶ G) t x = 0 := by
  rw [← res_unit]
  exact zero_comp_apply k T t x

theorem res_sub (a b : F ⟶ G) (t : SimplexCategoryᵒᵖ) (x : (M k T F).obj t) :
    res k T (a-b) t x = res k T a t x - res k T b t x := by
  apply eq_sub_iff_add_eq.mpr
  rw [← res_add,sub_add_cancel]

def signed (f : G ⟶ F) (g : Z ⟶ F) [HasBinaryBiproduct G Z] : G ⊞ Z ⟶ F :=
  biprod.fst ≫ f - biprod.snd ≫ g

variable [HasBinaryBiproduct G Z] {t : SimplexCategoryᵒᵖ}

def merge (a : (M k T G).obj t) (b : (M k T Z).obj t) : (M k T (G ⊞ Z)).obj t :=
  res k T biprod.inl t a + res k T biprod.inr t b

theorem left_merge (a : (M k T G).obj t) (b : (M k T Z).obj t) :
    res k T biprod.fst t (merge k T a b) = a := by
  rw [merge,map_add,← res_comp,← res_comp,biprod.inl_fst,biprod.inr_fst,res_id,res_zero,add_zero]

theorem right_merge (a : (M k T G).obj t) (b : (M k T Z).obj t) :
    res k T biprod.snd t (merge k T a b) = b := by
  rw [merge,map_add,← res_comp,← res_comp,biprod.inl_snd,biprod.inr_snd,res_id,res_zero,zero_add]

theorem merge_split (a : (M k T (G ⊞ Z)).obj t) :
    merge k T (res k T biprod.fst t a) (res k T biprod.snd t a) = a := by
  rw [merge,← res_comp,← res_comp,← res_add,biprod.total,res_id]

theorem signed_res (f : G ⟶ F) (g : Z ⟶ F) (a : (M k T (G ⊞ Z)).obj t) :
    res k T (signed f g) t a =
      res k T f t (res k T biprod.fst t a) - res k T g t (res k T biprod.snd t a) := by
  rw [signed,res_sub,res_comp,res_comp]

end GLCFoundations.SignedCospan
