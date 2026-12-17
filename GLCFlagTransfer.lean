import GLCFlagMatch
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} n}

variable {J : Type u} {D : Finset J ⥤ Kan.{u}} {X Y Z : Kan.{u}}
variable {a : nerve.{u} _⦋n⦌} {b : nerve.{u} _⦋m⦌}
variable {P Q : SSet.{u}} {d : ComposableArrows (Finset J) p}

open FieldStages (leg)
open PerfectNerve (Good)
variable {k : Type u} [Field k] (F : J → Ch k) (A : Ch k)

theorem transfer {K : SSet.{u+1}} (E : K ⟶ nerve.{u})
    (h : under (one (union F A)) ⟶ under E) (e : h ≫ target E = target (one (union F A)))
    (a : Good A) (l : IsColimitVertex E (h.app _ (lastCone _))) :
    IsColimitVertex E (h.app _ (overEdge (inclusion F A))) := by
  letI := Spaces.quasicategory.{u}
  let f := inclusion F A
  have p := Cylinder.push_initial (target E) (Assembly.target_lifts _) (h.app _ (through f))
  have r : (target E).app _ (h.app _ (through f)) = edge f :=
    (congrFun (NatTrans.congr_app e _) (through f)).trans (through_projection f)
  have u (i : Fin 2) : (under E).δ i (h.app _ (through f)) = h.app _ ((under (one (union F A))).δ i (through f)) :=
    (congrFun (h.naturality (SimplexCategory.δ i).op) (through f)).symm
  erw [r,u 1,u 0,through_start,through_end] at p
  exact p (witness F A a) l

abbrev chosen : (strictPart F A).toSSet _⦋0⦌ :=
  (sliceIso F A).hom.app _ (overEdge (inclusion F A))

theorem chosen_val : (chosen F A).val = image F A := image_eq F A

theorem initial_image_strict (a : Good A) :
    Span.Under.RightInitial (X := (strictPart F A).toSSet) (chosen F A) := by
  letI := Spaces.quasicategory.{u}
  apply (Cones.initial_iff (sliceIso F A) _).mp
  exact transfer F A (one (union F A)) (𝟙 _) rfl a (simplex_colimit _)

theorem to_original {K : SSet.{u+1}} {f g : K ⟶ nerve.{u}} (e : f = g) (x : ConeData f 0) :
    IsColimitVertex g (asDiagram e x) → IsColimitVertex f x := by
  subst g
  exact id

theorem full_of_union (a : Good A) (h : IsColimitVertex (diagram (stages F A)) (canonical F A).val) :
    IsColimitVertex (FiniteSupport.imageDiagram F A) (FiniteSupport.imageCone F A) := by
  apply to_original (diagram_eq F A)
  change IsColimitVertex _ (image F A)
  rw [← image_eq]
  exact transfer F A _ (expand (into F A)) rfl a h

end GLCFoundations.Spaces.Subsets
