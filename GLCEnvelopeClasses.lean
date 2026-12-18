import GLCEnvelopeTransport
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex.Envelope
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {X Y A : Ch k}
open Simplicial Opposite SimplicialCategory
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Cocones
open FieldStages.Weights (Direct.Data)
open FieldStages.Weights
open Spaces.Subsets (splice_sides sides)

open FiniteSupport (cut exhaust_linear)

theorem sum_support {J : Type u} (D : J → Ch k) (S : Stage (∐ D)) :
    ∃ s, inc S ≫ cut D s ≫ FiniteSupport.inc D s = inc S := by
  obtain ⟨fin,l,r,h⟩ := bounded S
  letI := fin
  choose c hc using fun i => exhaust_linear D i ((inc S).f i)
  let s := (Finset.Icc l r).sup c
  refine ⟨s,?_⟩
  ext1 i
  by_cases t : i ∈ Finset.Icc l r
  · exact hc i _ (Finset.le_sup (f := c) t)
  rw [Finset.mem_Icc] at t
  exact (h i (by omega)).eq_of_src _ _

theorem sum_classes (X : Ch k) (i : ℤ) (x : (∐ F X).homology i) :
    ∃ s, ∃ y, (homologyMap (leg X s) i).hom y = x := by
  obtain ⟨S,y,e⟩ := class_factor (∐ F X) i x
  obtain ⟨s,g⟩ := sum_support (F X) S
  let f := inc S ≫ cut (F X) s ≫ assemble X s
  have u : f ≫ leg X s = inc S := by
    unfold f leg
    rw [assoc,assoc,← assoc (assemble X s),assemble_readback,id_comp]
    exact g
  refine ⟨s,(homologyMap f i).hom y,?_⟩
  change (homologyMap f i ≫ homologyMap (leg X s) i).hom y = _
  rw [← homologyMap_comp,u,e]

open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge)

theorem down_initial (z : (full X) _⦋0⦌) :
    IsColimitVertex (nerveDiagram X) z ↔
    IsColimitVertex (Direct.diagram (pieces X)) ((down X).app _ z) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  exact Envelope.initial_iff (close X) rfl z

theorem covered (c : Comparison X) : c.Covered := by
  let y := (down X).app (op ⦋0⦌) c.source
  have hy := (down_initial c.source).mp c.initial
  obtain ⟨a,l,r⟩ := Square.initial_edge (small_initial X) y
  obtain ⟨g,t⟩ := chain_of_edge (X := ∐ F X) (Y := FiniteSubcomplex.apex c.source) a.tip
    (congrArg ConeData.tip l) ((congrArg ConeData.tip r).trans (simplicialNerveVertices.injective rfl))
  have h := (Telescope.Idem.Transfer.criterion (small_initial X) l r).mp hy
  rw [t,Square.apex_quasiIso k,arrow_edge] at h
  intro i x
  haveI : IsIso (homologyMap g i) := (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp h i)
  obtain ⟨b,hb⟩ := (ModuleCat.epi_iff_surjective (homologyMap g i)).mp inferInstance x
  obtain ⟨s,z,hz⟩ := sum_classes X i b
  let v := FiniteSupport.vertex s
  obtain ⟨p,q,u⟩ := Telescope.Idem.Transfer.sides v l r
  have e := gen_triangle (leg X s) g (c.legMap (coord X s)) (a.cells.app _ v)
    ⟨p.trans (small_legs X s),q.trans t,u.trans (c.factors (coord X s)).choose_spec.1⟩
  rw [← gen_comp] at e
  have m := ((mappingGen_eq_iff k _ _).mp e).some.homologyMap_eq i
  refine ⟨coord X s,z,?_⟩
  rw [m,homologyMap_comp]
  change (homologyMap g i).hom ((homologyMap (leg X s) i).hom z) = _
  rw [hz]
  exact hb

theorem colimit (X : Ch k) : IsColimitVertex (nerveDiagram X) (canonical X) := by
  obtain ⟨c⟩ := exists_comparison X
  exact c.iff_covered.mpr (covered c)

end GLCFoundations.FiniteSubcomplex.Envelope
