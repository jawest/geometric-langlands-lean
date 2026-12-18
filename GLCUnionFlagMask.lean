import GLCUnionFlagCover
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

def mask (s : Finset J) : small F A ⟶ small F A :=
  FiniteSupport.comparison F A ≫ takeAt F A s ≫ enter F A s

theorem mask_val (s : Finset J) (x : (small F A).obj t) :
    ((mask F A s).app t x).val =
      ((FiniteSupport.functor A).map (FiniteSupport.mask F s)).app t x.val := by
  rw [FiniteSupport.mask,Functor.map_comp];rfl

theorem masks (s b : Finset J) (x : (small F A).obj t) :
    (mask F A b).app t ((mask F A s).app t x) = (mask F A (s ⊓ b)).app t x := by
  apply Subtype.ext
  rw [mask_val,mask_val,mask_val,← FiniteSupport.masks,Functor.map_comp _ (FiniteSupport.mask F s) (FiniteSupport.mask F b)];rfl

variable {F A}
def In (x : (small F A).obj t) (s : Finset J) := (mask F A s).app t x = x

theorem here (s : Finset J) (y : (FiniteSupport.atStage F A s).obj t) :
    In ((enter F A s).app t y) s := by
  unfold In
  apply Subtype.ext
  rw [mask_val]
  exact FiniteSupport.fixes F A y

theorem In.map {s : Finset J} {x : (small F A).obj t} (h : In x s) (f : t ⟶ r) :
    In ((small F A).map f x) s :=
  (congrFun ((mask F A s).naturality f) x).trans (congrArg ((small F A).map f) h)

theorem In.mono {s b : Finset J} {x : (small F A).obj t} (h : In x s) (l : s ≤ b) : In x b := by
  have e := masks F A s b x
  rw [inf_eq_left.mpr l,h] at e
  exact e

theorem In.cap {s : Finset J} {x : (small F A).obj t} (h : In x s) (b : Finset J) :
    In ((mask F A b).app t x) (s ⊓ b) := by
  unfold In at *
  rw [masks,inf_left_comm,inf_idem,← masks,h]

theorem In.expand {s : Finset J} {x : (small F A).obj t} (h : In x s) :
    (enter F A s).app t ((takeAt F A s).app t x.val) = x := h

theorem In.raise {s b : Finset J} {x : (small F A).obj t} (h : In x s) (l : s ≤ b) :
    (up F A l).app t ((takeAt F A s).app t x.val) = (takeAt F A b).app t x.val := by
  rw [up,← FiniteSupport.agreeAt F l]
  exact congrArg (fun a => (takeAt F A b).app t a) (congrArg Subtype.val h.expand)

end Resolution
end GLCFoundations.Spaces.Subsets
