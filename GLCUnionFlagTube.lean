import GLCUnionFlagEnds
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
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Resolution
variable {J : Type u} {k : Type u} [Field k] (F : J → Ch k) (A : Ch k)
variable {n m p q : ℕ} {t r : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} q}
open FiniteSupport (small put enter takeAt up)

variable {F A}
def AtTop (x y : (bar F A ⊗ I).obj t) :=
  x.2 = clock t 1 ∧ y.2 = clock t 1 ∧
    (project F A).app t x.1 = (project F A).app t y.1

def tube (F : J → Ch k) (A : Ch k) : SSet.{u} where
  obj t := Quot (AtTop (F := F) (A := A) (t := t))
  map f := Quot.map ((bar F A ⊗ I).map f) (by
    intro x y h
    exact ⟨congrArg (I.map f) h.1,congrArg (I.map f) h.2.1,
      (congrFun ((project F A).naturality f) x.1).trans
        ((congrArg ((small F A).map f) h.2.2).trans
          (congrFun ((project F A).naturality f) y.1).symm)⟩)
  map_id t := by
    funext x
    induction x using Quot.ind with | _ z =>
    exact congrArg (Quot.mk AtTop) (FunctorToTypes.map_id_apply (bar F A ⊗ I) z)
  map_comp f g := by
    funext x
    induction x using Quot.ind with | _ z =>
    exact congrArg (Quot.mk AtTop) (FunctorToTypes.map_comp_apply (bar F A ⊗ I) f g z)

abbrev mark (x : (bar F A).obj t) (a : I.obj t) : (tube F A).obj t :=
  Quot.mk AtTop (x,a)

theorem mark_surj (z : (tube F A).obj t) : ∃ x a, mark x a = z := by
  induction z using Quot.ind with | _ z => exact ⟨z.1,z.2,rfl⟩

theorem top_eq {x y : (bar F A).obj t} (e : (project F A).app t x = (project F A).app t y) :
    mark x (clock t 1) = mark y (clock t 1) := Quot.sound (show AtTop _ _ from ⟨rfl,rfl,e⟩)

def time (F : J → Ch k) (A : Ch k) : tube F A ⟶ I where
  app _ := Quot.lift Prod.snd (fun _ _ h => h.1.trans h.2.1.symm)
  naturality _ _ _ := by funext z;induction z using Quot.ind;rfl

def bottom (F : J → Ch k) (A : Ch k) : (tube F A).Subcomplex where
  obj t z := (time F A).app t z = clock t 0
  map f z h := (congrFun ((time F A).naturality f) z).trans (congrArg (I.map f) h)

def base (F : J → Ch k) (A : Ch k) : bar F A ⟶ (bottom F A : SSet) where
  app t x := ⟨mark x (clock t 0),rfl⟩
  naturality _ _ _ := by funext x;exact Subtype.ext rfl

end Resolution
end GLCFoundations.Spaces.Subsets
