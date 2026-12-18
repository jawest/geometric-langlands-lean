import GLCUnionFlagAct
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

theorem twice (s b : Finset J) (x : (bar F A).obj t) :
    (projectTo F A b).app t ((projectTo F A s).app t x) = (projectTo F A (s ⊓ b)).app t x := by
  obtain ⟨z,rfl⟩ := gen_surj x
  have e : trim b (trim s z.d) = trim (s ⊓ b) z.d :=
    ComposableArrows.ext (fun i => inf_assoc _ _ _) (fun _ _ => Subsingleton.elim _ _)
  exact congrArg gen (show clip b (clip s z) = clip (s ⊓ b) z from tok_eq e rfl (masks _ _ _ _ _))

theorem supported (x : (bar F A).obj t) : ∃ s, (projectTo F A s).app t x = x := by
  obtain ⟨z,rfl⟩ := gen_surj x
  let s := z.d.obj (Fin.last z.p)
  have h (i) : z.d.obj i ≤ s := leOfHom (z.d.map (homOfLE (Fin.le_last i)))
  have e : trim s z.d = z.d :=
    ComposableArrows.ext (fun i => inf_eq_left.mpr (h i)) (fun _ _ => Subsingleton.elim _ _)
  exact ⟨s,congrArg gen (show clip s z = z from tok_eq e rfl (z.h.mono (h _)))⟩

theorem add_fixed (s : Finset J) (x : (bar F A).obj t) (a : I.obj t) :
    (projectTo F A s).app t ((append F A s).app t (x,a)) = (append F A s).app t (x,a) := by
  obtain ⟨z,rfl⟩ := gen_surj x
  exact congrArg gen (show clip s (add s z a) = add s z a from
    tok_eq (cap_trim s z.d) rfl (by rw [add];dsimp only; rw [masks,inf_idem]))

end Resolution
end GLCFoundations.Spaces.Subsets
