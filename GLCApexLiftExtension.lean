import GLCApexLiftMirror

/-! # A section of the actual map on leading slices -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Transport
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule

variable {k : Type u} [Field k] (T X : Ch k) {m n p q : ℕ} {t s : SimplexCategoryᵒᵖ}
open Cocones.Assembly PathExtension EndpointPath

abbrev base := point (C := Ch k) (model X)

theorem root_proj : (proj X).app _ (root X) = base X :=
  simplicialNerveVertices.injective rfl

theorem first_obj (z : (Slice (base X)).obj t) :
    obj (n := t.unop.len+1) z.val (first _) = model X :=
  congrArg (fun v : (ambient k) _⦋0⦌ => v.obj (pt (first 0))) z.property

theorem at_root (z : (Slice (base X)).obj t) :
    Cylinder.lead (X := full X) (t := t) (splice X (n := t.unop.len+1) z.val (first_obj X z)) = root X := by
  let g := SimplexCategory.const ⦋0⦌ ⦋t.unop.len+1⦌ 0
  refine (lift_map X z.val (first_obj X z) g rfl).trans ?_
  have e : pull (n := t.unop.len+1) z.val g = point (model X) := z.property
  have l (b : (ambient k) _⦋0⦌) (r : b = point (model X)) (u : obj b (first 0) = model X) :
      splice X b u = root X := by subst b;exact lift_root X
  exact l _ e _

def extendSlice : Slice (base X) ⟶ Slice (root X) where
  app t z := ⟨splice X (n := t.unop.len+1) z.val (first_obj X z),at_root X z⟩
  naturality := by
    intro t s φ
    funext z
    exact Subtype.ext (lift_map X z.val (first_obj X z) (Span.shift (arr φ.unop)) rfl).symm

def projectSlice : Slice (root X) ⟶ Slice (base X) where
  app t z := ⟨(proj X).app _ z.val,((sliced (proj X) (root X)).app t z).property.trans (root_proj X)⟩
  naturality _ _ φ := by
    funext z
    exact Subtype.ext (congrArg Subtype.val (congrFun ((sliced (proj X) (root X)).naturality φ) z))

theorem splitSlice : extendSlice X ≫ projectSlice X = 𝟙 _ := by
  apply NatTrans.ext
  funext t z
  exact Subtype.ext rfl

scoped instance quasi : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
scoped instance quasi_full : SSet.Quasicategory (full X) := under_quasi (strictStages X)

theorem slice_covers : Covers (projectSlice X) := by
  have h : Lifting.BeforeLast (proj X) := target_lifts _
  have aux (w : (ambient k) _⦋0⦌) (e : (proj X).app _ (root X) = w) :
      Covers (sliced (proj X) (root X) ≫ eqToHom (congrArg Slice e)) := by
    subst w; rw [eqToHom_refl,Category.comp_id];exact sliced_covers _ _ h
  have eq : sliced (proj X) (root X) ≫ eqToHom (congrArg Slice (root_proj X)) = projectSlice X := by
    apply NatTrans.ext
    funext t z
    apply Subtype.ext
    have l {x y : (ambient k) _⦋0⦌} (e : x = y) (b : (Slice x).obj t) :
        ((eqToHom (congrArg Slice e)).app t b).val = b.val := by subst y; rfl
    exact l (root_proj X) ((sliced (proj X) (root X)).app t z)
  rw [← eq]
  exact aux _ (root_proj X)

end GLCFoundations.FieldStages.Weights.Transport
