import GLCDiscardKernel
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Discard
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
open Direct
open scoped ZeroObject
open CategoryTheory.Category
namespace Rational
open SignedSpan.Rational (line)
open FiniteSupport.Rational (copies inAt outAt moving)
open HomologicalComplex CochainComplex
open FieldStages.Rational (U)

abbrev p (j : Label) : copies j ⟶ system.obj {j} :=
  Direct.Rational.singletonLeg j ≫ (sectionMap (sums copies) disk).app {j}

theorem p_leg (j : Label) : p j ≫ inclusion disk copies {j} = inAt j := by
  rw [p,inclusion,assoc,← assoc ((sectionMap _ _).app _)]
  change _ ≫ (biprod.inl : _ ⟶ _ ⊞ disk) ≫ biprod.fst ≫ _ = _
  rw [biprod.inl_fst_assoc]
  exact FieldStages.include_leg (FiniteSupport.sumFan copies) {j} ⟨j,Finset.mem_singleton_self _⟩

abbrev axis (j : Label) : (copies j).homology (-1) ≅ ModuleCat.of ℚ ℚ :=
  zeroDifferentialHomologyIso (fun i => U.homology i) (-1) ≪≫
    zeroDifferentialHomologyIso (fun _ => ModuleCat.of ℚ ℚ) (-1)

/-- Read the permanent class in H^{-1} at the colimit. -/
theorem survives (j : Label) :
    (axis j).inv ≫ homologyMap (p j) (-1) ≫ homologyMap (inclusion disk copies {j}) (-1) ≫
       homologyMap (outAt j) (-1) ≫ (axis j).hom = 𝟙 _ := by
  have e : inAt j ≫ outAt j = 𝟙 _ := (FiniteSupport.Rational.select j j).trans (if_pos rfl)
  rw [← assoc (homologyMap (p j) _),← homologyMap_comp,p_leg,← assoc (homologyMap _ _),
    ← homologyMap_comp,e,homologyMap_id,id_comp,Iso.inv_hom_id]

theorem support (j : Label) (s : Finset Label) :
    (∃ x, ((FiniteSupport.functor line).map (inclusion disk copies s)).app (op ⦋1⦌) x = moving j)
      ↔ j ∈ s := by
  rw [inclusion,CategoryTheory.Functor.map_comp]
  constructor
  · rintro ⟨x,e⟩
    exact (FiniteSupport.Rational.support_iff j s).mp ⟨_,e⟩
  intro h
  obtain ⟨x,hx⟩ := (FiniteSupport.Rational.support_iff j s).mpr h
  let a := (sectionMap (sums copies) disk).app s
  let b := (projection (sums copies) disk).app s
  have r : a ≫ b = 𝟙 _ := biprod.inl_fst
  refine ⟨((FiniteSupport.functor line).map a).app _ x,?_⟩
  change ((FiniteSupport.functor line).map a ≫ (FiniteSupport.functor line).map b ≫
    (FiniteSupport.functor line).map (FiniteSupport.inc copies s)).app (op ⦋1⦌) x = _
  rw [← assoc,← CategoryTheory.Functor.map_comp,r,CategoryTheory.Functor.map_id,id_comp]
  exact hx

end Rational

end GLCFoundations.FieldStages.Weights.Discard
