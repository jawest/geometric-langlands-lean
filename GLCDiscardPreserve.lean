import GLCDiscardImage
import GLCDiscardColimit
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
variable {J : Type u}
open Spaces (Kan fromSource action toSpaces applyCone)
open Spaces.Subsets (asDiagram to_original)
variable (A : Ch k) {D E : Finset J ⥤ Ch k} {X Y Z : Ch k}
variable {n p : ℕ} {t : SimplexCategoryᵒᵖ}

open CoherentNerve.Span (clock)
theorem map_transfer (π : D ⟶ E) (σ : E ⟶ D)
    (e : ∀ s, σ.app s ≫ π.app s = 𝟙 _) (M : Movie D D)
    (a : ∀ s t, (M.step s).app t (clock t 0) = constAt (𝟙 _) t)
    (b : ∀ s t, (M.step s).app t (clock t 1) = constAt (π.app s ≫ σ.app s) t)
    (y : Data E 0) (h : IsColimitVertex (Direct.diagram E ≫ toSpaces A) (applyCone (toSpaces A) y)) :
    IsColimitVertex (Direct.diagram D ≫ toSpaces A) (applyCone (toSpaces A) (along π y)) := by
  letI : SSet.Quasicategory (SimplicialNerve Kan.{u}) := Spaces.quasicategory
  apply to_original (strict_image A D)
  change IsColimitVertex _ (mapped A (along π y))
  rw [along_image]
  refine transfer _ (whiskerRight σ (repr A)) ?_ (postMovie A M) ?_ ?_ _ ?_
  · intro s
    change (repr A).map (σ.app s) ≫ (repr A).map (π.app s) = _
    rw [← CategoryTheory.Functor.map_comp,e,CategoryTheory.Functor.map_id]
    rfl
  · intro s t
    change post A ((M.step s).app t _) = constAt (𝟙 ((repr A).obj (D.obj s))) t
    rw [a,post_const,CategoryTheory.Functor.map_id]
  · intro s t
    change post A ((M.step s).app t _) = constAt ((repr A).map (π.app s) ≫ (repr A).map (σ.app s)) t
    rw [b,post_const,CategoryTheory.Functor.map_comp]
  have aux {K : SSet.{u+1}} {f g : K ⟶ Spaces.nerve.{u}} (e : f = g) (x : ConeData f 0) :
      IsColimitVertex f x → IsColimitVertex g (asDiagram e x) := by
    subst g; exact id
  exact aux (strict_image A E) _ h

variable (B : Ch k) (F : J → Ch k)

/-- Both statements concern the actual join cocone, including its tracks. -/
theorem preserved (H : Homotopy (𝟙 B) 0) (h : PerfectNerve.Good A) :
    IsColimitVertex (Direct.diagram (thick B F)) (cocone B F) ∧
    IsColimitVertex (Direct.diagram (thick B F) ≫ toSpaces A)
      (applyCone (toSpaces A) (cocone B F)) := by
  obtain ⟨M,a,b⟩ := reduction (sums F) B H
  exact ⟨colimit B F H,map_transfer A (projection (sums F) B) (sectionMap (sums F) B)
    (fun _ => biprod.inl_fst) M a b (root F) (Direct.preserved F A h).2⟩

end GLCFoundations.FieldStages.Weights.Discard
