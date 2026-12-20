import GLCWindowGlueSummit
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.WindowGlue
open scoped Classical
open CoherentNerve CoherentNerve.Cocones FilteredField
open Neighborhood (Window coneCondition)
open Overlap (view seen cut)
open SpaceBridge (Out)
variable {K S X P Y : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

variable [SSet.Quasicategory K] (h : coneCondition K) (d : K ⟶ S)

/-- The global initiality test can be evaluated entirely on compatible
target families and *their inverse limit* of right mapping spaces. -/
theorem criterion [SSet.Quasicategory S] (x : Family d 0) :
    IsColimitVertex d (Family.glue h x) ↔ ∀ y : Family d 0,
      Reflection.contracts (localMaps (Family.glue h x) (Family.glue h y)).sections := by
  rw [initial_iff _ h]
  refine ⟨fun c y => c _,fun c y => ?_⟩
  have v := c ((read d).app (op ⦋0⦌) y)
  rw [glue_read] at v
  exact v

theorem test_vertex (p : S ⟶ Y) (x : Family d 0) :
    Family.glue h ((test d p).app (op ⦋0⦌) x) = Spaces.applyCone p (Family.glue h x) :=
  congrFun (NatTrans.congr_app (test_glue h d p) (op ⦋0⦌)) x

/-- For a target reached by postcomposition, this identifies exactly
which compatible mapping families have to contract. -/
theorem tested_iff [SSet.Quasicategory Y] (p : S ⟶ Y) (x : Family d 0) :
    IsColimitVertex (d ≫ p) (Spaces.applyCone p (Family.glue h x)) ↔
    ∀ y : Family (d ≫ p) 0, Reflection.contracts
      (localMaps (Family.glue h ((test d p).app (op ⦋0⦌) x)) (Family.glue h y)).sections := by
  rw [← test_vertex]
  exact criterion h _ _

open Assembly.Union
variable {L : SSet.{u+1}}

/-- On an increasing tower in a parameter shape this recovers the
previous sequential assembly. Factorizations can be chosen independently
at each stage. Their compatibility follows from the mixed-cell gluing. -/
theorem tower (T : Tower L) (a : L ⟶ K) (i : ℕ) (W : Window K)
    (f : (T.dom i : SSet) ⟶ (W.val : SSet)) (e : f ≫ W.val.ι = (T.dom i).ι ≫ a) :
    (comparison h d).inv ≫ restrict a (d:=d) rfl ≫
      (T.comparison (a ≫ d)).hom ≫ T.project (a ≫ d) i =
    (localCones d).proj W ≫ restrict f (d:=W.val.ι ≫ d) (e:=T.part (a ≫ d) i)
      (by rw [← assoc,e,assoc]) := by
  rw [T.comparison_view,← cancel_epi (comparison h d).hom,Iso.hom_inv_id_assoc,
    ← assoc (comparison h d).hom,projection]
  apply NatTrans.ext
  funext t x
  apply ConeData.ext
  · rfl
  change (T.dom i).ι ≫ a ≫ x.cells = f ≫ W.val.ι ≫ x.cells
  rw [← assoc,← assoc,e]

end GLCFoundations.WindowGlue
