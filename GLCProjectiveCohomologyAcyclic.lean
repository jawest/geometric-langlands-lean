import GLCProjectiveCohomologyGlue
import GLCProjectiveCohomologyInjectives
import GLCProjectiveCohomologyConnecting

/-! If differences are onto on every pair of opens of a Noetherian space, then the sheaf has zero positive cohomology. Successive injective cokernels retain the two-open property. -/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace GLC1.ProjectiveLine.Cohomology
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open Abelian
variable {X : TopCat.{u}} [NoetherianSpace X]
  {S : ShortComplex (Ab X)} (h : S.ShortExact) (H₀ : PairwiseLifts S.X₁)

include h H₀ in
theorem quotient_restrict [Injective S.X₂] {U V : Opens X} (e : V ≤ U) :
    Function.Surjective (res S.X₃ e) := by
  intro x
  obtain ⟨y, rfl⟩ := sections_surjective h H₀ V x
  obtain ⟨z, rfl⟩ := injective_res S.X₂ (homOfLE e) y
  exact ⟨app S.g U z, natural S.g e z⟩

include h H₀ in
theorem quotient_lifts [Injective S.X₂] : PairwiseLifts S.X₃ := by
  intro U V x
  obtain ⟨y, hy⟩ := quotient_restrict h H₀ (show U ⊓ V ≤ U from inf_le_left) x
  exact ⟨y, 0, by rw [map_zero, sub_zero, hy]⟩

omit [NoetherianSpace X] in
theorem inj_vanish (F : Ab X) [Injective F] (n : ℕ) : Subsingleton (H F (n + 1)) :=
  ⟨fun x y => (Ext.eq_zero_of_injective x).trans (Ext.eq_zero_of_injective y).symm⟩

include h H₀ in
theorem first_vanish [Injective S.X₂] : Subsingleton (H S.X₁ 1) := by
  have zero (x : H S.X₁ 1) : x = 0 := by
    obtain ⟨y, rfl⟩ := connecting_surj h (inj_vanish S.X₂ 0) x
    exact (connecting_zero h y).mpr (sections_surjective h H₀ ⊤ y)
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

def Acyclic (F : Ab X) : Prop := ∀ n : ℕ, Subsingleton (H F (n + 1))

theorem acyclic_of_pairs (F : Ab X) (hf : PairwiseLifts F) : Acyclic F := by
  letI := enough X
  intro n
  induction n generalizing F with
  | zero =>
    exact first_vanish (ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel
      (Injective.ι F)) (by infer_instance) (by infer_instance)) hf
  | succ n ih =>
    have e := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel
      (Injective.ι F)) (by infer_instance) (by infer_instance)
    exact vanish_next e (n + 1) (inj_vanish _ _) (ih _ (quotient_lifts e hf))

end
end GLC1.ProjectiveLine.Cohomology
