import GLCUnionFlagTube
import GLCUnionFlagTrim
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
variable {F A}
theorem forget (s : Finset J) (x : (bar F A).obj t) (a : I.obj t) :
    (project F A).app t ((append F A s).app t (x,a)) =
    (mask F A s).app t ((project F A).app t x) := by
  obtain ⟨z,rfl⟩ := gen_surj x
  rfl

theorem forget_one (s : Finset J) {x y : (bar F A).obj t}
    (e : (project F A).app t x = (project F A).app t y) :
    (append F A s).app t (x,clock t 1) = (append F A s).app t (y,clock t 1) := by
  obtain ⟨z,rfl⟩ := gen_surj x
  obtain ⟨w,rfl⟩ := gen_surj y
  refine (time_one s z).trans (Eq.trans ?_ (time_one s w).symm)
  exact congrArg gen (tok_eq rfl rfl (congrArg ((mask F A s).app t) e))

def slide (F : J → Ch k) (A : Ch k) (s : Finset J) : tube F A ⊗ I ⟶ tube F A where
  app t z := Quot.lift (fun x : (bar F A ⊗ I).obj t =>
    mark ((append F A s).app t x) (meet x.2 z.2)) (by
      rintro ⟨x,a⟩ ⟨y,b⟩ ⟨ha,hb,e⟩
      dsimp only at ha hb ⊢
      subst a b
      rw [forget_one s e]) z.1
  naturality := by
    intro t r f
    funext ⟨z,b⟩
    obtain ⟨x,a,rfl⟩ := mark_surj z
    exact congrArg (fun w => mark w (I.map f (meet a b))) (congrFun ((append F A s).naturality f) (x,a))

def turn (F : J → Ch k) (A : Ch k) (s : Finset J) : tube F A ⊗ I ⟶ tube F A where
  app t z := Quot.lift (fun x : (bar F A ⊗ I).obj t =>
    mark ((append F A s).app t (x.1,meet x.2 z.2)) x.2) (by
      rintro ⟨x,a⟩ ⟨y,b⟩ ⟨ha,hb,e⟩
      dsimp only at ha hb ⊢
      subst a b
      apply top_eq
      rw [forget,forget,e]) z.1
  naturality := by
    intro t r f
    funext ⟨z,b⟩
    obtain ⟨x,a,rfl⟩ := mark_surj z
    exact congrArg (fun w => mark w (I.map f a)) (congrFun ((append F A s).naturality f) (x,meet a b))

def shrink (F : J → Ch k) (A : Ch k) (s : Finset J) := endpoint (tube F A) 0 ≫ turn F A s

theorem trim_mark (s : Finset J) (x : (bar F A).obj t) (a : I.obj t) :
    (shrink F A s).app t (mark x a) = mark ((projectTo F A s).app t x) a := by
  change mark ((append F A s).app t (x,meet a (clock t 0))) _ = _
  rw [meet_zero]
  obtain ⟨z,rfl⟩ := gen_surj x
  exact congrArg (fun w => mark w a) (time_zero s z)

end Resolution
end GLCFoundations.Spaces.Subsets
