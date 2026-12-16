import GLCSpanConeInitial

/-! # Additive restriction in each degree of the actual simplicial mapping modules -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex Preadditive
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.SignedSpan
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule MappingFiber PathExtension EndpointPath ConeTrack
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G Z : CochainComplex A ℤ}

abbrev M (X : CochainComplex A ℤ) := mappingModule k X T
abbrev res (f : F ⟶ G) (t : SimplexCategoryᵒᵖ) := ((restrict k T f).app t).hom

theorem res_comp (f : F ⟶ G) (g : G ⟶ Z) (t : SimplexCategoryᵒᵖ) (x : (M k T Z).obj t) :
    res k T (f ≫ g) t x = res k T f t (res k T g t x) := by
  have e : restrict k T (f ≫ g) = restrict k T g ≫ restrict k T f := by
    rw [restrict_eq,restrict_eq,restrict_eq,precompose_comp,Functor.map_comp,Functor.map_comp]
  exact congrArg (fun p => ModuleCat.Hom.hom p x) (NatTrans.congr_app e t)

theorem res_id (t : SimplexCategoryᵒᵖ) (x : (M k T F).obj t) : res k T (𝟙 F) t x = x := by
  have e : restrict k T (𝟙 F) = 𝟙 _ := by
    rw [restrict_eq,precompose_id,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
    rfl
  exact congrArg (fun p => ModuleCat.Hom.hom p x) (NatTrans.congr_app e t)

theorem unit_add (a b : F ⟶ G) (t : SimplexCategoryᵒᵖ) :
    (mappingUnitEquiv k F G (a+b)).app t PUnit.unit =
    (show (mappingModule k F G).obj t from (mappingUnitEquiv k F G a).app t PUnit.unit) +
    (show (mappingModule k F G).obj t from (mappingUnitEquiv k F G b).app t PUnit.unit) := by
  let θ := (SimplexCategory.const t.unop ⦋0⦌ 0).op
  have h (f : F ⟶ G) : (mappingUnitEquiv k F G f).app t PUnit.unit =
      ((mappingModule k F G).map θ).hom ((vertexHomEquiv k F G).symm f) := by
    rw [← mappingUnitEquiv_vertex]
    exact congrFun ((mappingUnitEquiv k F G f).naturality θ) PUnit.unit
  rw [h,h,h,map_add,map_add]

theorem res_unit (f : F ⟶ G) (t : SimplexCategoryᵒᵖ) (x : (M k T G).obj t) :
    ((mappingSSetEnrichment k).comp F G T).app t
      ((mappingUnitEquiv k F G f).app t PUnit.unit,x) = res k T f t x :=
  congrFun (NatTrans.congr_app (precomposition k T f) t) x

theorem res_add (a b : F ⟶ G) (t : SimplexCategoryᵒᵖ) (x : (M k T G).obj t) :
    res k T (a+b) t x = res k T a t x + res k T b t x := by
  rw [← res_unit,← res_unit,← res_unit,unit_add]
  change composeSimplex k F G T (n := t.unop.len) x (_ + _) =
    composeSimplex k F G T (n := t.unop.len) x _ + composeSimplex k F G T (n := t.unop.len) x _
  rw [composeSimplex,TensorProduct.tmul_add,map_add]
  rfl

theorem res_zero (t : SimplexCategoryᵒᵖ) (x : (M k T G).obj t) :
    res k T (0 : F ⟶ G) t x = 0 := by
  rw [← res_unit]
  exact zero_comp_apply k T t x

theorem res_sub (a b : F ⟶ G) (t : SimplexCategoryᵒᵖ) (x : (M k T G).obj t) :
    res k T (a-b) t x = res k T a t x - res k T b t x := by
  apply eq_sub_iff_add_eq.mpr
  rw [← res_add,sub_add_cancel]

def signed (f : F ⟶ G) (g : F ⟶ Z) [HasBinaryBiproduct G Z] : F ⟶ G ⊞ Z :=
  f ≫ biprod.inl - g ≫ biprod.inr

variable [HasBinaryBiproduct G Z] {t : SimplexCategoryᵒᵖ}

def merge (a : (M k T G).obj t) (b : (M k T Z).obj t) : (M k T (G ⊞ Z)).obj t :=
  res k T biprod.fst t a + res k T biprod.snd t b

theorem left_merge (a : (M k T G).obj t) (b : (M k T Z).obj t) :
    res k T biprod.inl t (merge k T a b) = a := by
  rw [merge,map_add,← res_comp,← res_comp,biprod.inl_fst,biprod.inl_snd,res_id,res_zero,add_zero]

theorem right_merge (a : (M k T G).obj t) (b : (M k T Z).obj t) :
    res k T biprod.inr t (merge k T a b) = b := by
  rw [merge,map_add,← res_comp,← res_comp,biprod.inr_fst,biprod.inr_snd,res_id,res_zero,zero_add]

theorem merge_split (a : (M k T (G ⊞ Z)).obj t) :
    merge k T (res k T biprod.inl t a) (res k T biprod.inr t a) = a := by
  rw [merge,← res_comp,← res_comp,← res_add,biprod.total,res_id]

theorem signed_res (f : F ⟶ G) (g : F ⟶ Z) (a : (M k T (G ⊞ Z)).obj t) :
    res k T (signed f g) t a =
      res k T f t (res k T biprod.inl t a) - res k T g t (res k T biprod.inr t a) := by
  rw [signed,res_sub,res_comp,res_comp]

end GLCFoundations.SignedSpan
