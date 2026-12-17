import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.CategoryTheory.Abelian.Refinements

/-! Consecutive cycles of an exact cochain complex form short exact sequences. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.RGamma
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

open CochainComplex
variable {C : Type*} [Category C] [Abelian C] {K L : CochainComplex C ℤ}

variable (K) (i : ℤ)
def cycleRow : ShortComplex C :=
  ShortComplex.mk (K.iCycles i) (K.toCycles i (i+1)) (by
    rw [← cancel_mono (K.iCycles (i+1)), Category.assoc, K.toCycles_i, K.iCycles_d,
      Limits.zero_comp])

theorem epi_cycles (h : K.ExactAt (i+1)) : Epi (K.toCycles i (i+1)) := by
  have a (j k : ℤ) (e : (ComplexShape.up ℤ).prev k = j) (hk : K.ExactAt k) :
      Epi (K.toCycles j k) := by
    subst j
    exact (ShortComplex.exact_iff_epi_toCycles (K.sc k)).mp hk
  exact a _ _ (ComplexShape.prev_eq' _ rfl) h

theorem cycle_exact (h : K.ExactAt (i+1)) : (cycleRow K i).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ (by dsimp [cycleRow]; infer_instance) (epi_cycles K i h)
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A x hx
  have hd : x ≫ K.d i (i+1) = 0 := by
    rw [← K.toCycles_i, ← Category.assoc, show x ≫ K.toCycles i (i+1) = 0 from hx,
      Limits.zero_comp]
  exact ⟨A, 𝟙 A, inferInstance, K.liftCycles x (i+1) (ComplexShape.next_eq' _ rfl) hd,
    (Category.id_comp x).trans (K.liftCycles_i _ _ _ _).symm⟩

theorem cycles_zero (h : IsZero (K.X i)) : IsZero (K.cycles i) := by
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (K.iCycles i)]
  exact h.eq_of_tgt _ _

end
end GLC1.ProjectiveLine.Cartier.RGamma
