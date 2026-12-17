import GLCFlagGlue
import GLCFlagValue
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

theorem onTail (a : nerve.{u} _⦋n⦌) (x : (paths j j').obj t) :
    (Bridge.onTail a j j').app t (upPath x) = (a.map _ _).app t x :=
  Span.same_val (x := j) (y := j') Bridge.tail_pad (Bridge.bumped a j) (Bridge.bumped a j') rfl rfl x

def via (c : Cocone D) (x : Bridge.Port a c.pt) : Grid D a where
  atVertex j := restrictMaps c (x.run j)
  suffix := by
    intro p d i j l t u v y
    change (Bridge.pre (c.ι.app (d.obj i.down)) _).app t ((x.run l).app t (Right.join v (upPath y))) =
      (sHomComp _ _ _).app t ((Bridge.pre (c.ι.app (d.obj i.down)) _).app t ((x.run j).app t v),
        (a.map _ _).app t y)
    rw [x.law,onTail,Bridge.pre_post]
    rfl

def Flat (w : Grid D a) := ∀ j, (w.atVertex j).Flat

theorem flat_via (c : Cocone D) (x : Bridge.Port a c.pt) : Flat (via c x) :=
  fun _ => flat c _

theorem detect (w v : P ⟶ sHom (union F A) Y)
    (e : ∀ s, w ≫ Bridge.pre ((into F A).ι.app s) Y = v ≫ Bridge.pre ((into F A).ι.app s) Y) :
    w = v := by
  have h : restrictMaps (into F A) w = restrictMaps (into F A) v :=
    flat_ext (flat _ _) (flat _ _) e
  exact (glue F A _ (flat (into F A) v)).unique h rfl

theorem via_inj : Function.Injective (via (a := a) (into F A)) := by
  intro x y e
  apply Bridge.Port.ext
  funext i
  have h := congrArg (fun w => w.atVertex i) e
  exact (glue F A _ (flat (into F A) (y.run i))).unique h rfl

end GLCFoundations.Spaces.Subsets
