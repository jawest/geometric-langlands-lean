import GLCLegsParameter
import GLCLegsFamily
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Legs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (clock)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Matching (shrink)
open Assembly (Covers)
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open EndpointPath (I hold)
variable {X Y Z S K P : SSet.{u+1}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}

def terminal : I.{u+1}.Subcomplex where
  obj t x := x.down = SimplexCategory.const _ _ 1
  map φ _ h := by
    change φ.unop ≫ _ = _
    rw [h]
    rfl

theorem stable : Matching.Stable arrowCap.{u} terminal where
  sub := le_top
  tip := rfl
  add := by
    intro n x hx
    change Right.extend x.val.down ≫ crush 1 0 = SimplexCategory.const _ _ 1
    change x.val.down = SimplexCategory.const _ _ 1 at hx
    rw [hx]
    ext i : 3
    induction i using Fin.lastCases with
    | last =>
      change (crush 1 0).toOrderHom ((Right.extend _).toOrderHom (Fin.last _)) = _
      rw [Right.extend_tip]
      rfl
    | cast i =>
      change (crush 1 0).toOrderHom ((Right.extend _).toOrderHom i.castSucc) = _
      rw [Right.extend_old]
      rfl

theorem colimit [SSet.Quasicategory S] (p : X _⦋1⦌) (f : X ⟶ S) :
    IsColimitVertex (D p ≫ f) (cone p f) := by
  have e : cone p f = lastCone (D p ≫ f) := by
    apply read_inj
    rw [lastCone_read,SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv ((lastCone (D p)).cells ≫ Spaces.applyMixed f 0) = _
    rw [SSet.yonedaEquiv_comp]
    change f.app _ (Cocones.read (d:=D p) (n:=0) (lastCone (D p))) = _
    rw [lastCone_read]
    exact congrFun (f.naturality (crush 1 0).op) _
  rw [e]
  exact simplex_colimit _

theorem blocked [SSet.Quasicategory S] {d : I ⟶ S} {b : ConeData d 0}
    (v : (Out (seen origin b) (seen origin b)) _⦋0⦌)
    (no : ∀ T : S _⦋2⦌, S.δ 2 T = b.cells.app _ last → S.δ 0 T = v.val.tip →
      S.δ 1 T = b.cells.app _ last → False) :
    (∀ w : Chart (rim b) (tips b v), last ∉ w.dom.obj _) ∧ ¬Pass (chart b v) stable := by
  have h (w : Chart (rim b) (tips b v)) (l : last ∈ w.dom.obj _) : False := by
    obtain ⟨T,i,j,k⟩ := forced b v w l
    exact no T i j k
  refine ⟨h,fun e => ?_⟩
  obtain ⟨w,j,_⟩ := (neighbor_iff _ stable).mpr e
  exact h w (by rw [j]; trivial)

end GLCFoundations.FilteredField.Legs
