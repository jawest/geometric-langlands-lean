import GLCDiscardGrid
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Discard
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
variable {k : Type u} [Field k]
open Direct
open scoped ZeroObject
open CategoryTheory.Category
variable {X Y Z B : Ch k} {t : SimplexCategoryᵒᵖ}
open CoherentNerve.Span (clock)
open EndpointPath (I)
abbrev Val (X Y : Ch k) (t : SimplexCategoryᵒᵖ) := (mappingModule k X Y).obj t

abbrev plus (x y : (sHom X Y).obj t) : (sHom X Y).obj t := (show Val X Y t from x) + (show Val X Y t from y)

theorem add_const (a b : X ⟶ Y) :
    plus (constAt a t) (constAt b t) = constAt (a+b) t :=
  (SignedSpan.unit_add k a b t).symm

theorem comp_add (a : (sHom X Y).obj t) (b c : (sHom Y Z).obj t) :
    comp a (plus b c) = plus (comp a b) (comp a c) := by
  change composeSimplex k X Y Z (n := t.unop.len) ((show Val Y Z t from b) + (show Val Y Z t from c)) a =
    composeSimplex k X Y Z (n := t.unop.len) b a + composeSimplex k X Y Z (n := t.unop.len) c a
  rw [composeSimplex,TensorProduct.add_tmul,map_add]; rfl

theorem add_comp (a b : (sHom X Y).obj t) (c : (sHom Y Z).obj t) :
    comp (plus a b) c = plus (comp a c) (comp b c) := by
  change composeSimplex k X Y Z (n := t.unop.len) c ((show Val X Y t from a) + (show Val X Y t from b)) =
    composeSimplex k X Y Z (n := t.unop.len) c a + composeSimplex k X Y Z (n := t.unop.len) c b
  rw [composeSimplex,TensorProduct.tmul_add,map_add]; rfl

theorem annihilate {x : (sHom X Y).obj t} (h : plus x x = x) :
    x = constAt (0 : X ⟶ Y) t := by
  have e (z : Val X Y t) (hz : z + z = z) : z = 0 := add_left_cancel (hz.trans (add_zero z).symm)
  exact (e x h).trans (e _ (show plus (constAt (0 : X ⟶ Y) t) (constAt 0 t) = constAt 0 t by
    rw [add_const,add_zero])).symm

theorem left_zero (b : (sHom Y Z).obj t) :
    comp (constAt (0 : X ⟶ Y) t) b = constAt 0 t := by
  apply annihilate
  rw [← add_comp,add_const,add_zero]

theorem right_zero (a : (sHom X Y).obj t) :
    comp a (constAt (0 : Y ⟶ Z) t) = constAt 0 t := by
  apply annihilate
  rw [← comp_add,add_const,add_zero]

theorem path (H : Homotopy (𝟙 B) 0) :
    ∃ f : I ⟶ sHom B B, (∀ t, f.app t (clock t 0) = constAt (𝟙 B) t) ∧
      ∀ t, f.app t (clock t 1) = constAt 0 t := by
  obtain ⟨e,h,g⟩ := (homotopy_iff_mappingEdge k _ _).mp ⟨H⟩
  refine ⟨SSet.yonedaEquiv.symm e,fun t => ?_,fun t => ?_⟩
  · change (sHom B B).map (Span.clock.{u} t 0).down.op e = _
    rw [show (Span.clock.{u} t 0).down = down t.unop.len ≫ SimplexCategory.δ 1 from by change (_ : t.unop ⟶ ⦋1⦌) = _; ext i : 3; rfl,op_comp,FunctorToTypes.map_comp_apply]
    exact (congrArg ((sHom B B).map (down t.unop.len).op) h).trans
      (congrFun ((eHomEquiv SSet (𝟙 B)).naturality (down t.unop.len).op) PUnit.unit).symm
  change (sHom B B).map (Span.clock.{u} t 1).down.op e = _
  rw [show (Span.clock.{u} t 1).down = down t.unop.len ≫ SimplexCategory.δ 0 from by change (_ : t.unop ⟶ ⦋1⦌) = _; ext i : 3; rfl,op_comp,FunctorToTypes.map_comp_apply]
  exact (congrArg ((sHom B B).map (down t.unop.len).op) g).trans
    (congrFun ((eHomEquiv SSet (0 : B ⟶ B)).naturality (down t.unop.len).op) PUnit.unit).symm

end GLCFoundations.FieldStages.Weights.Discard
