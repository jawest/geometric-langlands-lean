import GLCUnionFlagLocal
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
theorem project_onto (x : (small F A).obj t) : ∃ z, (project F A).app t z = x := by
  obtain ⟨s,y,h⟩ := x.property
  exact ⟨vertexAt s _ (here s y),Subtype.ext h⟩

def sectionAt (x : (small F A).obj t) := (project_onto x).choose

def top (F : J → Ch k) (A : Ch k) : small F A ⟶ tube F A where
  app t x := mark (sectionAt x) (clock t 1)
  naturality := by
    intro t r f
    funext x
    apply top_eq
    exact (project_onto _).choose_spec.trans (((congrFun ((project F A).naturality f) (sectionAt x)).trans
      (congrArg ((small F A).map f) (project_onto x).choose_spec)).symm)

theorem top_project (x : (bar F A).obj t) :
    (top F A).app t ((project F A).app t x) = mark x (clock t 1) :=
  top_eq (project_onto _).choose_spec

def point (F : J → Ch k) (A : Ch k) : tube F A ⟶ small F A where
  app t := Quot.lift (fun z => (project F A).app t z.1) (fun _ _ h => h.2.2)
  naturality := by
    intro t r f
    funext x
    obtain ⟨y,a,rfl⟩ := mark_surj x
    exact congrFun ((project F A).naturality f) y

def rep (x : (tube F A).obj t) := (mark_surj x).choose

theorem rep_spec (x : (tube F A).obj t) :
    (project F A).app t (rep x) = (point F A).app t x := by
  obtain ⟨a,h⟩ := (mark_surj x).choose_spec
  exact congrArg ((point F A).app t) h

theorem inj : Function.Injective (fun x : (bar F A).obj t => mark x (clock t 0)) := by
  let l : (tube F A).obj t → Option ((bar F A).obj t) :=
    Quot.lift (fun z => if z.2 = clock t 1 then none else some z.1)
      (by intro x y e; dsimp only; rw [if_pos e.1,if_pos e.2.1])
  have n : Span.clock.{u} t 0 ≠ clock t 1 := by
    intro e
    have : (0 : Fin 2) = 1 := congrArg (fun z : I.obj t => z.down.toOrderHom 0) e
    contradiction
  have h (x : (bar F A).obj t) : l (mark x (clock t 0)) = some x := if_neg n
  intro x y e
  exact Option.some.inj ((h x).symm.trans ((congrArg l e).trans (h y)))

theorem rep_base (x : (bar F A).obj t) : rep (mark x (clock t 0)) = x := by
  obtain ⟨a,h⟩ := (mark_surj (mark x (clock t 0))).choose_spec
  have e : a = clock t 0 := congrArg ((time F A).app t) h
  subst a
  exact inj h

variable {P X Y : SSet.{u}}

theorem ev_rest (g : P ⟶ X) (x : P.obj t) (y : (maps X Y).obj t) :
    (Spaces.eval P Y).app t (x,(Spaces.restrict g Y).app t y) =
    (Spaces.eval X Y).app t (g.app t x,y) := by
  have h := Straight.read_restrict (𝟙 (maps X Y)) g
  rw [Category.id_comp,Straight.read,Straight.read,MonoidalClosed.uncurry_eq,
    MonoidalClosed.uncurry_eq] at h
  exact congrFun (NatTrans.congr_app h t) (y,x)

end Resolution
end GLCFoundations.Spaces.Subsets
