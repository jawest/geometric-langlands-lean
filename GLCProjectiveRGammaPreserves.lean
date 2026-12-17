import GLCProjectiveRGammaCone
import GLCProjectiveRGammaShift
import GLCProjectiveAugmentRead

/-! Γ preserves quasi-isomorphisms between bounded-below complexes of Γ-acyclic sheaves. No assumption on injective resolutions of complexes. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.RGamma
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

open TopologicalSpace Cohomology CochainComplex
variable {X : TopCat.{u}} {K L : CochainComplex (Ab X) ℤ}

open Augmentation
instance gamma_additive (X : TopCat.{u}) : (sections X).Additive where
  map_add := by intros; rfl

abbrev gamma (X : TopCat.{u}) := (sections X).mapHomologicalComplex (ComplexShape.up ℤ)

theorem boundary (b : ℤ) [K.IsStrictlyGE b] (a : Good K) (e : K.Acyclic)
    (i : ℤ) (x : Cohomology.Global (K.X (i+1))) (hx : app (K.d (i+1) (i+1+1)) ⊤ x = 0) :
    ∃ y : Cohomology.Global (K.X i), app (K.d i (i+1)) ⊤ y = x := by
  have he : app (K.toCycles (i+1) (i+1+1)) ⊤ x = 0 := by
    apply injective_app (K.iCycles (i+1+1)) ⊤
    rw [map_zero]
    change app (K.toCycles (i+1) (i+1+1) ≫ K.iCycles (i+1+1)) ⊤ x = _
    rwa [K.toCycles_i]
  obtain ⟨z,hz⟩ := lift_kernel (cycle_exact K (i+1) (e _)) ⊤ x he
  obtain ⟨y,hy⟩ := onto_global (cycle_exact K i (e _)) (cycles_acyclic b a e i) z
  refine ⟨y, ?_⟩
  rw [← K.toCycles_i]
  exact (congrArg (app (K.iCycles (i+1)) ⊤) hy).trans hz

theorem gamma_exact (b : ℤ) [K.IsStrictlyGE b] (a : Good K) (e : K.Acyclic) :
    ((gamma X).obj K).Acyclic := by
  suffices ∀ i : ℤ, ((gamma X).obj K).ExactAt (i+1) by
    intro j
    simpa using this (j-1)
  intro i
  rw [HomologicalComplex.exactAt_iff' _ i (i+1) (i+1+1)
    (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl), ShortComplex.ab_exact_iff]
  exact boundary b a e i

theorem good_cone (f : K ⟶ L) (a : Good K) (b : Good L) : Good (mappingCone f) :=
  fun i => middle_acyclic (coneSplit f i).shortExact (b i) (a (i+1))

theorem preserves (f : K ⟶ L) (m n : ℤ) [K.IsStrictlyGE m] [L.IsStrictlyGE n]
    (a : Good K) (b : Good L) (q : QuasiIso f) : QuasiIso ((gamma X).map f) := by
  haveI := cone_bound f m n
  have h := gamma_exact (min (m-1) n) (good_cone f a b) ((cone_iff f).mp q)
  apply (cone_iff _).mpr
  intro i
  exact (h i).of_iso (mappingCone.mapHomologicalComplexIso f (sections X))

end
end GLC1.ProjectiveLine.Cartier.RGamma
