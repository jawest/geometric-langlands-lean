import GLCReedyContract
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
open CoherentNerve CochainComplex HomologicalComplex SimplicialModule
open scoped Classical ZeroObject

open CategoryTheory.Abelian.DoldKan (N Γ)
open MonoidalCategory PathExtension
open Cocones.Assembly
variable {k : Type u} [Field k] {X Y Z : SimplicialObject (Mod k)} {n : ℕ}

/-- An inverse simplicial module map with both inverse laws witnessed
by simplicial homotopies of the underlying spaces fixing zero. -/
def BasedEquiv (g : X ⟶ Y) :=
  ∃ v : Y ⟶ X, Deforms (g ≫ v) ∧ Deforms (v ≫ g)

attribute [local instance] eqv

/-- Over a field, lift an inverse on all normalized homology groups to
a generalized inverse, then contract the two acyclic complements. -/
theorem equivalence (g : X ⟶ Y) (h : ∀ n, IsIso (effect n g)) : BasedEquiv g := by
  let a (i : ℕ) := inv (effect i g)
  let m : N.obj Y ⟶ N.obj X := Split.realize a
  let v : Y ⟶ X := N.preimage m
  have hv : N.map v = m := N.map_preimage _
  have tri : v ≫ g ≫ v = v := by
    apply N.map_injective
    rw [Functor.map_comp,Functor.map_comp,hv]
    exact Split.absorb _ a (fun i => IsIso.inv_hom_id (effect i g))
  have val (i : ℕ) : effect i v = a i := by
    rw [effect,hv]
    exact Split.value _ _
  refine ⟨v,deform _ ?_ ?_,deform _ ?_ ?_⟩
  · rw [assoc,tri]
  · intro i
    rw [← effect_comp,val]
    exact IsIso.hom_inv_id _
  · rw [← assoc,assoc v g v,tri]
  intro i
  rw [← effect_comp,val]
  exact IsIso.inv_hom_id _

end GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
