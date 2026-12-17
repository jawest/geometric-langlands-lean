import GLCFlagStrict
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

theorem image_flat (j : V.{u} 0) : ((view (image F A)).atVertex j).Flat := by
  intro p d i t u v w
  rfl

theorem image_value (d : Word J p) (j : V.{u} 0)
    (u : (Right.leg i).obj t) (v : (link j).obj t) :
    (read (image F A) d i j).app t (u,v) =
    (eHomEquiv SSet ((total F A).ι.app (d.obj i.down))).app t PUnit.unit := by
  have e : j = first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  subst j
  refine (((view (image F A)).atVertex (first 0)).constant_value (image_flat F A _) d u v).trans ?_
  let s := d.obj i.down
  let x := ComposableArrows.mk₀ s
  have h : raw (image F A) x = edge ((total F A).ι.app s) :=
    (FiniteSupport.image_leg F A s).2
  exact Span.same_val (x := L 0 (first 0)) (y := R 0 (first 0)) h
    (src (image F A) x _) (dst (image F A) x _) rfl rfl (splice (seed t) v)

end GLCFoundations.Spaces.Subsets
