import GLCSubstageClasses
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex
open scoped Classical
open FieldStages.Weights (Ch)
variable {k : Type u} [Field k] {X Y A : Ch k}

theorem to_cycles (f : A ⟶ X) (i j : ℤ) :
    A.toCycles j i ≫ cyclesMap f i = f.f j ≫ X.toCycles j i := by
  apply (cancel_mono (X.iCycles i)).mp
  rw [assoc,cyclesMap_i,← assoc,toCycles_i,assoc,toCycles_i,f.comm]

/-- Any relation killing a cohomology class is witnessed in a larger
finite subcomplex, obtained by adding a single primitive. -/
theorem eventual_zero {S : Stage X} (i : ℤ) (x : (obj S).homology i)
    (h : (homologyMap (inc S) i).hom x = 0) :
    ∃ T : Stage X, ∃ e : S ≤ T, (homologyMap (incl e) i).hom x = 0 := by
  let j := (ComplexShape.up ℤ).prev i
  let D := ShortComplex.mk (X.toCycles j i) (X.homologyπ i) (X.toCycles_comp_homologyπ _ _)
  have hd : D.Exact := D.exact_of_g_is_cokernel (X.homologyIsCokernel j i rfl)
  let a := fieldCohomologySection (obj S) i
  have z : D.g.hom ((cyclesMap (inc S) i).hom (a.hom x)) = 0 := by
    change (a ≫ cyclesMap (inc S) i ≫ X.homologyπ i).hom x = 0
    rw [← homologyπ_naturality,← assoc,fieldCohomologySection_π,id_comp,h]
  obtain ⟨b,hb⟩ := D.moduleCat_exact_iff.mp hd _ z
  let R := generated (X := X) {⟨j,b⟩}
  let T := S ⊔ R
  let e : S ≤ T := le_sup_left
  let w : (obj T).X j :=
    ⟨b,Stage.le_def.mp (show R ≤ T from le_sup_right) j (contains (Finset.mem_singleton_self _))⟩
  have l : ((obj T).toCycles j i).hom w = (cyclesMap (incl e) i).hom (a.hom x) := by
    apply (ModuleCat.mono_iff_injective (cyclesMap (inc T) i)).mp inferInstance
    change ((obj T).toCycles j i ≫ cyclesMap (inc T) i).hom w =
      (cyclesMap (incl e) i ≫ cyclesMap (inc T) i).hom (a.hom x)
    rw [to_cycles,← cyclesMap_comp,incl_inc]
    exact hb
  refine ⟨T,e,?_⟩
  have r := congrArg ((obj T).homologyπ i).hom l.symm
  change (a ≫ cyclesMap (incl e) i ≫ (obj T).homologyπ i).hom x =
    ((obj T).toCycles j i ≫ (obj T).homologyπ i).hom w at r
  rw [← homologyπ_naturality,← assoc,fieldCohomologySection_π,id_comp,
    toCycles_comp_homologyπ] at r
  exact r

end GLCFoundations.FiniteSubcomplex
