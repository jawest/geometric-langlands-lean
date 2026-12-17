import GLCFlagTriangle
import GLCFlagWitness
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

theorem apply_pre {U : Kan.{u}} (f : U ⟶ X) (g : X ⟶ Y) :
    (Bridge.pre f Y).app t ((eHomEquiv SSet g).app t PUnit.unit) =
    (eHomEquiv SSet (f ≫ g)).app t PUnit.unit := by
  rw [← Bridge.precomp,strictComp]
  rfl

theorem overEdge_read (f : X ⟶ Y) (v : (link (first.{u} 0)).obj t) :
    ((singleCell (overEdge f)).read.run (first 0)).app t v =
      (eHomEquiv SSet f).app t PUnit.unit := by
  let z := singleCell (overEdge f)
  have h : z.val = edge f := read_pack _ _ _
  exact Span.same_val (x := first 1) (y := bump (first 0)) h
    z.base (z.node (first 0)) rfl rfl v

theorem same_entry {a b : nerve.{u} _⦋n⦌} (w : Grid D a) (z : Grid D b) (e : a = b)
    (h : ∀ {p} (d : Word J p) {i : V.{u} p} {j : V.{u} n} {t}
        (u : (Right.leg i).obj t) (v : (link j).obj t),
      Right.move rfl (congrArg (fun a => Bridge.atPt a j) e) (((w.atVertex j).run d i).app t (u,v)) =
        ((z.atVertex j).run d i).app t (u,v)) :
    (Sigma.mk a w : Entry D n) = Sigma.mk b z := by
  subst b
  apply congrArg (Sigma.mk a)
  apply Grid.ext
  funext j
  apply Tracks.ext
  funext p d i
  apply NatTrans.ext
  funext t x
  exact h d x.1 x.2

theorem image_eq : spread (into F A) (overEdge (inclusion F A)) = image F A := by
  apply encode.injective
  unfold spread
  change Sigma.mk _ (view (build _)) = Sigma.mk _ (view _)
  rw [view_build]
  have v : (overEdge (inclusion F A)).tip = (image F A).tip := by
    apply simplicialNerveVertices.injective
    rfl
  apply same_entry _ _ v
  intro p d i j t u v
  have e : j = first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  subst j
  change (Bridge.pre ((into F A).ι.app (d.obj i.down)) (whole F A)).app t
    (((singleCell (overEdge (inclusion F A))).read.run (first 0)).app t v) =
      (read (image F A) d i (first 0)).app t (u,v)
  erw [overEdge_read,apply_pre,image_value]
  rfl

end GLCFoundations.Spaces.Subsets
