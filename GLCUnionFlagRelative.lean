import GLCUnionFlagChoice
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

variable (Y : SSet.{u})
abbrev index := Spaces.restrict (project F A) Y
def fixed : (maps (bar F A) Y).Subcomplex where
  obj t := Set.range ((index F A Y).app t)
  map f := by
    rintro _ ⟨v,rfl⟩
    exact ⟨_,congrFun ((index F A Y).naturality f) v⟩

def boundary : Coverage.Wall (bottom F A) ⊤ (fixed F A Y) Y where
  val {t} z _ p _ := (Spaces.eval _ Y).app t (rep z,p)
  nat := by
    intro t r f z h p e
    refine Eq.trans ?_ (congrFun ((Spaces.eval (bar F A) Y).naturality f) (rep z,p))
    rcases e with hz|⟨v,rfl⟩
    · obtain ⟨x,a,rfl⟩ := mark_surj z
      change a = clock t 0 at hz
      subst a
      change (Spaces.eval _ Y).app r (rep (mark ((bar F A).map f x) (clock r 0)),(maps (bar F A) Y).map f p) =
        (Spaces.eval _ Y).app r ((bar F A).map f (rep (mark x (clock t 0))),(maps (bar F A) Y).map f p)
      rw [rep_base,rep_base]
    change (Spaces.eval _ Y).app r (_, (maps (bar F A) Y).map f ((index F A Y).app t v)) =
      (Spaces.eval _ Y).app r ((bar F A).map f (rep z),
        (maps (bar F A) Y).map f ((index F A Y).app t v))
    have a := congrFun ((index F A Y).naturality f) v
    have b := congrFun ((project F A).naturality f) (rep z)
    simp only [types_comp_apply] at a b
    rw [← a,index,ev_rest,ev_rest,rep_spec,b,rep_spec]
    exact congrArg (fun a => (Spaces.eval _ Y).app r (a,(maps (small F A) Y).map f v)) (congrFun ((point F A).naturality f) z)

theorem extend [SSet.KanComplex Y] :
    ∃ v : tube F A ⊗ maps (bar F A) Y ⟶ Y,
      (∀ {t} x p, v.app t (mark x (clock t 0),p) = (Spaces.eval _ Y).app t (x,p)) ∧
      (∀ {t} x p, v.app t ((top F A).app t x,(index F A Y).app t p) =
        (Spaces.eval _ Y).app t (x,p)) := by
  obtain ⟨v,h⟩ := global_ext F A (boundary F A Y)
  let u : tube F A ⟶ ((⊤ : (tube F A).Subcomplex) : SSet) :=
    {app := fun _ x => ⟨x,trivial⟩, naturality := fun _ _ _ => rfl}
  refine ⟨u ▷ _ ≫ v,?_,?_⟩
  · intro t x p
    refine (h (mark x (clock t 0)) trivial p (Or.inl rfl)).trans ?_
    exact congrArg (fun w => (Spaces.eval _ Y).app t (w,p)) (rep_base x)
  intro t x p
  refine (h ((top F A).app t x) trivial _ (Or.inr ⟨p,rfl⟩)).trans ?_
  change (Spaces.eval _ Y).app t (rep _,(Spaces.restrict (project F A) Y).app t p) = _
  rw [ev_rest,rep_spec]
  exact congrArg (fun a => (Spaces.eval _ Y).app t (a,p)) (project_onto x).choose_spec

end Resolution
end GLCFoundations.Spaces.Subsets
