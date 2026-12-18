import GLCDiscardAction
import GLCDiscardRepair
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Discard
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
open Sums (link)
open Spaces.Subsets (Word)
open Direct
open scoped ZeroObject
open CategoryTheory.Category
variable {J : Type u}
variable {C : Type (u+1)} [Category.{u} C] [SimplicialCategory C]
variable {n m p q : ℕ} {t r : SimplexCategoryᵒᵖ}
variable {i j : V.{u} n} {l l' : V.{u} p} {s : Word J p}
variable {X Y Z W : C} {D E : Finset J ⥤ C}
open Spaces.Bridge (tick_const)
open CoherentNerve.Span (clock)
open EndpointPath (I)

variable (π : D ⟶ E) (σ : E ⟶ D)
abbrev along (c : Data E n) : Data D n := (pull π).app (op ⦋n⦌) c

theorem along_run (c : Data E n) (j : V.{u} n) (s : Word J p) (l : V.{u} p)
    (u : (Right.leg l).obj t) (v : (link j).obj t) :
    ((getRow (along π c) j).run s l).app t (u,v) =
      comp (constAt (π.app (s.obj l.down)) t)
        (((getRow c j).run s l).app t (u,v)) :=
  actData_run (still π) c (clock _ 0) j s l u v

theorem retract (e : ∀ s, σ.app s ≫ π.app s = 𝟙 _) :
    pull π ≫ pull σ = 𝟙 _ := by
  apply NatTrans.ext
  funext t z
  change along σ (along π (n := t.unop.len) z) = z
  refine equal_data rfl ?_
  intro j p s l t u v
  rw [along_run,along_run,← triple,strict_pair,e,first_id]; rfl

/-- A strictly natural enriched deformation retract transports
initiality in the entire join cocone category. -/
theorem transfer [SSet.Quasicategory (SimplicialNerve C)]
    (e : ∀ s, σ.app s ≫ π.app s = 𝟙 _) (M : Movie D D)
    (a : ∀ s t, (M.step s).app t (clock t 0) = constAt (𝟙 _) t)
    (b : ∀ s t, (M.step s).app t (clock t 1) = constAt (π.app s ≫ σ.app s) t)
    (y : Data E 0) (h : IsColimitVertex (Direct.diagram E) y) :
    IsColimitVertex (Direct.diagram D) (along π y) := by
  letI := Assembly.under_quasi (Direct.diagram D)
  refine deform_initial (deform M) (Assembly.left_of_before (Assembly.target_lifts _))
    (pull π) (pull σ) (retract π σ e) ?_ ?_ (fun _ _ _ => rfl) h
  · intro t z
    change actData M (n := t.unop.len) z (clock _ 0) = along π (along σ z)
    refine equal_data rfl ?_
    intro j p s l t u v
    rw [actData_run,tick_const,along_run,along_run,← triple,strict_pair]
    erw [b]; rfl
  intro t z
  change actData M (n := t.unop.len) z (clock _ 1) = z
  refine equal_data rfl ?_
  intro j p s l t u v
  rw [actData_run,tick_const]
  erw [a,first_id]; rfl

end GLCFoundations.FieldStages.Weights.Discard
