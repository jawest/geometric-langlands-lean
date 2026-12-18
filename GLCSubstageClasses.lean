import GLCSubstageUnion
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex
open scoped Classical
open FieldStages.Weights (Ch)
variable {k : Type u} [Field k] {X Y A : Ch k}

/-- Every actual cohomology class comes from a single finite stage.
Only a representative of this one class needs to lie in the stage. -/
theorem class_factor (X : Ch k) (i : ℤ) (x : X.homology i) :
    ∃ S : Stage X, ∃ y, (homologyMap (inc S) i).hom y = x := by
  let v : ModuleCat.of k k ⟶ X.homology i := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x)
  let c := v ≫ fieldCohomologySection X i
  obtain ⟨S,h⟩ := linear_bound (X := X) i (c ≫ X.iCycles i)
  let f : ModuleCat.of k k ⟶ (obj S).X i :=
    ModuleCat.ofHom ((c ≫ X.iCycles i).hom.codRestrict (S.W i) h)
  have e : f ≫ (inc S).f i = c ≫ X.iCycles i := rfl
  have h0 : f ≫ (obj S).d i (i+1) = 0 := by
    apply (cancel_mono ((inc S).f (i+1))).mp
    rw [assoc,← (inc S).comm,← assoc,e,assoc,iCycles_d,comp_zero,zero_comp]
  let z := (obj S).liftCycles f (i+1) ((ComplexShape.up ℤ).next_eq'
    (show (ComplexShape.up ℤ).Rel i (i+1) from rfl)) h0
  have a : z ≫ cyclesMap (inc S) i = c := by
    apply (cancel_mono (X.iCycles i)).mp
    rw [assoc,cyclesMap_i,← assoc,liftCycles_i,e]
  refine ⟨S,(z ≫ (obj S).homologyπ i).hom 1,?_⟩
  change (z ≫ (obj S).homologyπ i ≫ homologyMap (inc S) i).hom 1 = x
  rw [homologyπ_naturality,← assoc,a]
  unfold c
  rw [assoc,fieldCohomologySection_π,comp_id]
  exact LinearMap.toSpanSingleton_one k _ x

theorem surj_of_factors (f : Y ⟶ X)
    (h : ∀ S : Stage X, ∃ g : obj S ⟶ Y, Nonempty (Homotopy (g ≫ f) (inc S))) (i : ℤ) :
    Function.Surjective (homologyMap f i).hom := by
  intro x
  obtain ⟨S,y,e⟩ := class_factor X i x
  obtain ⟨g,⟨w⟩⟩ := h S
  refine ⟨(homologyMap g i).hom y,?_⟩
  change (homologyMap g i ≫ homologyMap f i).hom y = x
  rw [← homologyMap_comp,w.homologyMap_eq,e]

end GLCFoundations.FiniteSubcomplex
