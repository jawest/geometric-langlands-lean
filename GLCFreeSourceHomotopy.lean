import GLCMappingUnit
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Evaluation of maps and homotopies from the free degree-zero source

A chain map out of the free degree-zero module is a cycle in the
target. Two such maps are homotopic precisely when their evaluations
differ by a boundary. This is a calculation for the homotopy category,
not yet a comparison with derived-category morphisms.
-/

open CategoryTheory
open CochainComplex.HomComplex
set_option warningAsError true

namespace GLCFoundations

variable (R : Type*) [CommRing R]
variable {G : CochainComplex (ModuleCat R) ℤ}

private theorem evalUnit_delta (i j : ℤ) (z : Cochain (unitComplex R) G i) :
    evalUnit R G j (δ i j z) = (G.d i j).hom (evalUnit R G i z) := by
  have h := (evalUnitIso R G).hom.comm i j
  exact congrArg (fun f => f.hom z) h.symm

/-- Evaluation of a chain map at the generator of the free module. -/
noncomputable def evalFreeMap (f : unitComplex R ⟶ G) : G.X 0 :=
  evalUnit R G 0 (Cochain.ofHom f)

theorem evalFreeMap_closed (f : unitComplex R ⟶ G) :
    (G.d 0 1).hom (evalFreeMap R f) = 0 := by
  rw [evalFreeMap, ← evalUnit_delta]
  simp

/-- Chain maps out of the free rank-one module in degree zero correspond
to degree-zero cycles, not to cohomology classes before taking homotopy. -/
noncomputable def freeMapCycleEquiv :
    (unitComplex R ⟶ G) ≃ LinearMap.ker (G.d 0 1).hom := by
  apply Equiv.ofBijective (fun f => ⟨evalFreeMap R f, evalFreeMap_closed R f⟩)
  constructor
  · intro f g h
    have hz := (evalUnit_bijective R G 0).1 (congrArg Subtype.val h)
    exact Cochain.ofHom_injective hz
  · intro x
    obtain ⟨z, hz⟩ := (evalUnit_bijective R G 0).2 x.val
    have hc : δ 0 1 z = 0 := by
      apply (evalUnit_bijective R G 1).1
      rw [evalUnit_delta, hz, map_zero]
      exact x.property
    refine ⟨(Cocycle.mk z 1 (zero_add 1) hc).homOf, Subtype.ext ?_⟩
    change evalUnit R G 0 (Cochain.ofHom (Cocycle.mk z 1 (zero_add 1) hc).homOf) = x.val
    simpa only [Cocycle.cochain_ofHom_homOf_eq_coe] using hz

/-- Homotopy between maps from the free source is exactly equivalence
modulo the degree-zero boundaries. -/
theorem freeMap_homotopy_iff (f g : unitComplex R ⟶ G) :
    Nonempty (Homotopy f g) ↔
      ∃ a : G.X (-1), (G.d (-1) 0).hom a = evalFreeMap R f - evalFreeMap R g := by
  constructor
  · rintro ⟨h⟩
    refine ⟨evalUnit R G (-1) (Cochain.ofHomotopy h), ?_⟩
    rw [← evalUnit_delta, δ_ofHomotopy, map_sub]
    rfl
  · rintro ⟨a, ha⟩
    obtain ⟨z, hz⟩ := (evalUnit_bijective R G (-1)).2 a
    refine ⟨(Cochain.equivHomotopy f g).symm ⟨z, ?_⟩⟩
    apply (evalUnit_bijective R G 0).1
    rw [map_add, evalUnit_delta, hz, ha]
    exact (sub_add_cancel _ _).symm

/-- The short complex computing degree-zero cohomology of a target. -/
abbrev freeMapShort (G : CochainComplex (ModuleCat R) ℤ) := G.sc' (-1) 0 1

/-- Evaluate a chain map and take its concrete cohomology class. -/
noncomputable def freeMapClass (f : unitComplex R ⟶ G) :
    (freeMapShort R G).moduleCatHomology :=
  (freeMapShort R G).moduleCatHomologyπ.hom (freeMapCycleEquiv R f)

theorem freeMapClass_surjective : Function.Surjective (freeMapClass R (G := G)) :=
  ((LinearMap.range (freeMapShort R G).moduleCatToCycles).mkQ_surjective).comp
    (freeMapCycleEquiv R).surjective

/-- The fibers of the class map are exactly the chain-homotopy classes. -/
theorem freeMapClass_eq_iff (f g : unitComplex R ⟶ G) :
    freeMapClass R f = freeMapClass R g ↔ Nonempty (Homotopy f g) := by
  rw [freeMap_homotopy_iff]
  change Submodule.Quotient.mk (freeMapCycleEquiv R f) =
    (Submodule.Quotient.mk (freeMapCycleEquiv R g) : (freeMapShort R G).moduleCatHomology) ↔ _
  rw [Submodule.Quotient.eq]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, Subtype.ext ha⟩

private abbrev freeQuot := HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)

private noncomputable def freeHomotopyClassEquiv :
    ((freeQuot R).obj (unitComplex R) ⟶ (freeQuot R).obj G) ≃
      (freeMapShort R G).moduleCatHomology := by
  apply Equiv.ofBijective (fun f => freeMapClass R f.out)
  constructor
  · intro f g h
    obtain ⟨ho⟩ := (freeMapClass_eq_iff R f.out g.out).mp h
    simpa using HomotopyCategory.eq_of_homotopy _ _ ho
  · intro x
    obtain ⟨f, hf⟩ := freeMapClass_surjective R (G := G) x
    exact ⟨(freeQuot R).map f, ((freeMapClass_eq_iff R _ _).2
      ⟨HomotopyCategory.homotopyOutMap f⟩).trans hf⟩

/-- The concrete quotient of cycles is Mathlib's degree-zero homology. -/
noncomputable def freeMapHomologyIso :
    G.homology 0 ≅ (freeMapShort R G).moduleCatHomology :=
  G.homologyIsoSc' (-1) 0 1
    (ComplexShape.prev_eq' _ (by decide : (ComplexShape.up ℤ).Rel (-1) 0))
    (ComplexShape.next_eq' _ (by decide : (ComplexShape.up ℤ).Rel 0 1)) ≪≫
      (freeMapShort R G).moduleCatHomologyIso

/-- Ordinary homotopy-category morphisms from the free degree-zero
module are precisely elements of degree-zero cohomology. -/
noncomputable def freeHomotopyEquiv :
    ((freeQuot R).obj (unitComplex R) ⟶ (freeQuot R).obj G) ≃ G.homology 0 :=
  (freeHomotopyClassEquiv R).trans
    (freeMapHomologyIso R).symm.toLinearEquiv.toEquiv

/-- On a chain map, the comparison is evaluation followed by
projection onto cohomology. -/
theorem freeHomotopyEquiv_map (f : unitComplex R ⟶ G) :
    freeHomotopyEquiv R ((freeQuot R).map f) =
      (freeMapHomologyIso R).inv.hom (freeMapClass R f) := by
  change (freeMapHomologyIso R).inv.hom (freeMapClass R ((freeQuot R).map f).out) = _
  rw [(freeMapClass_eq_iff R _ _).2 ⟨HomotopyCategory.homotopyOutMap f⟩]
  rfl

private theorem freeMapClass_add (f g : unitComplex R ⟶ G) :
    freeMapClass R (f + g) = freeMapClass R f + freeMapClass R g := by
  rw [freeMapClass, freeMapClass, freeMapClass, ← map_add]
  congr 1

private theorem freeMapClass_smul (a : R) (f : unitComplex R ⟶ G) :
    freeMapClass R (a • f) = a • freeMapClass R f := by
  rw [freeMapClass, freeMapClass, ← map_smul]
  congr 1

/-- The comparison of homotopy classes with cohomology is scalar-linear. -/
noncomputable def freeHomotopyLinearEquiv :
    ((freeQuot R).obj (unitComplex R) ⟶ (freeQuot R).obj G) ≃ₗ[R] G.homology 0 :=
  { freeHomotopyEquiv R with
    map_add' := by
      intro f g
      obtain ⟨f, rfl⟩ := (freeQuot R).map_surjective f
      obtain ⟨g, rfl⟩ := (freeQuot R).map_surjective g
      change freeHomotopyEquiv R ((freeQuot R).map f + (freeQuot R).map g) =
        freeHomotopyEquiv R ((freeQuot R).map f) + freeHomotopyEquiv R ((freeQuot R).map g)
      rw [← Functor.map_add, freeHomotopyEquiv_map, freeHomotopyEquiv_map,
        freeHomotopyEquiv_map, freeMapClass_add, map_add]
    map_smul' := by
      intro a f
      obtain ⟨f, rfl⟩ := (freeQuot R).map_surjective f
      change freeHomotopyEquiv R (a • (freeQuot R).map f) =
        a • freeHomotopyEquiv R ((freeQuot R).map f)
      rw [← Functor.map_smul, freeHomotopyEquiv_map,
        freeHomotopyEquiv_map, freeMapClass_smul, map_smul] }

end GLCFoundations
