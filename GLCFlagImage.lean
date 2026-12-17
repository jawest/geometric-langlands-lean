import GLCFlagParameters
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

def stages : Finset J ⥤ Kan.{u} where
  obj s := (fromSource A).obj ((FieldStages.diagram F).obj s)
  map h := (FiniteSupport.functor A).map ((FieldStages.diagram F).map h)
  map_id s := (FieldStages.diagram F ⋙ FiniteSupport.functor A).map_id s
  map_comp f g := (FieldStages.diagram F ⋙ FiniteSupport.functor A).map_comp f g

abbrev union : Kan.{u} := ⟨FiniteSupport.small F A,FiniteSupport.small_kan F A⟩
abbrev whole := (fromSource A).obj (∐ F)

theorem action_post {B C : Ch k} (f : B ⟶ C) :
    eHomEquiv SSet f ≫ action A B C = eHomEquiv SSet (post A f) := by
  rw [← arrow_post A f]
  exact ((eHomEquiv SSet (X := (fromSource A).obj B) (Y := (fromSource A).obj C)).apply_symm_apply
    (eHomEquiv SSet f ≫ action A B C)).symm

theorem diagram_eq : FiniteSupport.imageDiagram F A = diagram (stages F A) := by
  apply NatTrans.ext
  funext s z
  refine nerve_ext (n := s.unop.len) (d := (FiniteSupport.imageDiagram F A).app s z)
    (e := (diagram (stages F A)).app s z) (fun _ => rfl) ?_
  intro i j t v
  let f := (FieldStages.diagram F).map (z.down.map
    (homOfLE (show i.down ≤ j.down from SimplicialThickening.Path.le
      (J := V _) (i := i) (j := j) (v.obj 0))))
  change (eHomEquiv SSet f ≫ action A _ _).app t PUnit.unit =
    (eHomEquiv SSet (show (fromSource A).obj _ ⟶ (fromSource A).obj _ from
      (FiniteSupport.functor A).map f)).app t PUnit.unit
  rw [action_post,FiniteSupport.post]

def asDiagram {K : SSet.{u+1}} {f g : K ⟶ nerve.{u}} (e : f = g) (x : ConeData f n) :
    ConeData g n where
  tip := x.tip
  cells := x.cells
  base := x.base.trans e
  tail := x.tail

abbrev image := asDiagram (diagram_eq F A) (FiniteSupport.imageCone F A)

end GLCFoundations.Spaces.Subsets
