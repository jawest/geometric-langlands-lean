import GLCSpectralWeightSpaces
import GLCSpectralWeightIso

/-! # Strict character decomposition for dg modules with Laurent coaction -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}
open scoped TensorProduct DirectSum
open LaurentPolynomial
variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

variable (A : Coacted k)

theorem rebuild_injective : Function.Injective (rebuild A).val.val := by
  intro x y e
  apply DirectSum.ext
  intro i
  have he := (rebuild_component A i.down x).symm.trans
    ((congrArg (project A i.down).val e).trans (rebuild_component A i.down y))
  exact Subtype.ext (p := fun z => z ∈ fixed A i.down) he

theorem rebuild_surjective : Function.Surjective (rebuild A).val.val := by
  intro x
  refine ⟨∑ i ∈ weights A x, (put (space A) i).val (toFixed A i x),?_⟩
  rw [map_sum]
  exact (Finset.sum_congr rfl (fun i _ => rebuild_put A i (toFixed A i x))).trans
    (project_sum A x)

theorem rebuild_gr (j : ℤ) (x : (total (space A)).V)
    (h : (rebuild A).val.val x ∈ A.base.M.gr j) : x ∈ (total (space A)).M.gr j := by
  intro i
  have e := (project A i.down).property.1 j _ h
  rw [rebuild_component] at e
  exact e

def rebuildIso : realize (space A) ≅ A :=
  strictIso (rebuild A) ⟨rebuild_injective A,rebuild_surjective A⟩ (rebuild_gr A)

instance pack_equivalence (k : Type u) [Field k] : (pack k).IsEquivalence where
  essSurj := ⟨fun B => ⟨space B,⟨rebuildIso B⟩⟩⟩

def laurentEquivalence (k : Type u) [Field k] : Family k ≌ Coacted k :=
  (pack k).asEquivalence

end
end GLCSpectral.Weight
