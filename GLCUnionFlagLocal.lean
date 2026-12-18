import GLCUnionFlagMove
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

open Transport (meet meet_zero meet_one meet_swap)
def piece (s : Finset J) : (tube F A).Subcomplex where
  obj t x := (shrink F A s).app t x = x
  map f x h := (congrFun ((shrink F A s).naturality f) x).trans (congrArg ((tube F A).map f) h)

def H (s : Finset J) : Coverage.Move (piece F A s) where
  app t z := ⟨(slide F A s).app t (z.1.val,z.2),by
    generalize z.1.val = x
    obtain ⟨x,a,rfl⟩ := mark_surj x
    change (shrink F A s).app t (mark ((append F A s).app t (x,a)) (meet a z.2)) = _
    rw [trim_mark,add_fixed];rfl⟩
  naturality _ _ f := funext fun z => Subtype.ext (congrFun ((slide F A s).naturality f) (z.1.val,z.2))

def G (s : Finset J) : Coverage.Move (piece F A s) where
  app t z := ⟨(turn F A s).app t (z.1.val,z.2),by
    generalize z.1.val = x
    obtain ⟨x,a,rfl⟩ := mark_surj x
    change (shrink F A s).app t (mark ((append F A s).app t (x,meet a z.2)) a) = _
    rw [trim_mark,add_fixed];rfl⟩
  naturality _ _ f := funext fun z => Subtype.ext (congrFun ((turn F A s).naturality f) (z.1.val,z.2))

theorem local_ext (s : Finset J) : Coverage.Extends (bottom F A) (piece F A s) := by
  apply Coverage.retracts (H F A s) (G F A s)
  · intro t x h i
    rcases x with ⟨x,hx⟩
    obtain ⟨x,a,rfl⟩ := mark_surj x
    change a = clock t 0 at h
    change meet a i = _
    rw [h,meet_swap,meet_zero]
  · intro t x h i
    rcases x with ⟨x,hx⟩
    obtain ⟨x,a,rfl⟩ := mark_surj x
    exact h
  · intro t x
    rcases x with ⟨x,hx⟩
    obtain ⟨x,a,rfl⟩ := mark_surj x
    exact meet_zero a
  · ext t x : 2
    apply Subtype.ext
    rcases x with ⟨x,hx⟩
    obtain ⟨x,a,rfl⟩ := mark_surj x
    change mark ((append F A s).app t (x,a)) (meet a (clock t 1)) =
      mark ((append F A s).app t (x,meet a (clock t 1))) a
    rw [meet_one]
  ext t x : 2
  exact Subtype.ext x.property

theorem global_ext : Coverage.Extends (bottom F A) ⊤ := by
  have e (s b : Finset J) {t} (x : (tube F A).obj t) :
      (shrink F A b).app t ((shrink F A s).app t x) = (shrink F A (s ⊓ b)).app t x := by
    obtain ⟨x,a,rfl⟩ := mark_surj x
    rw [trim_mark,trim_mark,trim_mark,twice]
  apply Coverage.cover (piece F A) _ _ (local_ext F A)
  · intro t x
    obtain ⟨x,a,rfl⟩ := mark_surj x
    obtain ⟨s,h⟩ := supported x
    exact ⟨s,(trim_mark s x a).trans (congrArg (fun w => mark w a) h)⟩
  · intro i j l t x h
    have a := e i j x
    change (shrink F A i).app t x = x at h
    rw [h,inf_eq_left.mpr l] at a
    exact a.trans h
  intro i j t x h
  exact (e i j x).symm.trans ((congrArg ((shrink F A j).app t) h.1).trans h.2)

end Resolution
end GLCFoundations.Spaces.Subsets
