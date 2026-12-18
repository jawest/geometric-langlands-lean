import GLCSubstageClasses
import GLCSubstageAugment
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex
open scoped Classical
open FieldStages.Weights (Ch)
variable {k : Type u} [Field k] {X Y A : Ch k}
open scoped FieldStages.Weights
open FieldStages.Weights (ambient)
open CoherentNerve CoherentNerve.Cocones
open Simplicial Opposite SimplicialCategory
open FieldStages.Weights.Telescope.Idem
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides)
open Poset (shape vertex)

abbrev nerveDiagram (X : Ch k) := Poset.strictDiagram (diagram X)
abbrev canonical (X : Ch k) := Poset.cone (cocone X)
abbrev full (X : Ch k) := under (nerveDiagram X)
abbrev apex (z : ConeData (nerveDiagram X) 0) : Ch k := simplicialNerveVertices z.tip

theorem legs (S : Stage X) : (canonical X).cells.app _ (vertex S) = edge (inc S) :=
  Poset.leg_edge (cocone X) S

structure Comparison (X : Ch k) where
  source : ConeData (nerveDiagram X) 0
  initial : IsColimitVertex (nerveDiagram X) source
  arrow : (full X) _⦋1⦌
  start : (full X).δ 1 arrow = source
  finish : (full X).δ 0 arrow = canonical X
  map : apex source ⟶ X
  tip : arrow.tip = edge map

theorem exists_comparison (X : Ch k) : Nonempty (Comparison X) := by
  obtain ⟨z,h⟩ := Assembly.Union.Tower.lifted_colimit
    (K := CategoryTheory.nerve (Stage X)) (nerveDiagram X)
  obtain ⟨a,i,j⟩ := Square.initial_edge h (canonical X)
  obtain ⟨f,t⟩ := chain_of_edge (X := apex z) (Y := X) a.tip
    ((congrArg ConeData.tip i).trans (simplicialNerveVertices.injective rfl))
    (congrArg ConeData.tip j)
  exact ⟨z,h,a,i,j,f,t⟩

namespace Comparison
variable (c : Comparison X)

theorem factors (S : Stage X) :
    ∃ g : obj S ⟶ apex c.source, c.source.cells.app _ (vertex S) = edge g ∧
      Nonempty (Homotopy (g ≫ c.map) (inc S)) := by
  let v := vertex S
  obtain ⟨g,r⟩ := chain_of_edge (X := obj S) (Y := apex c.source)
    (Transfer.leg v c.source)
    ((namedLeg v c.source).src_eq.trans (simplicialNerveVertices.injective rfl))
    ((namedLeg v c.source).tgt_eq.trans (simplicialNerveVertices.injective rfl))
  obtain ⟨a,b,d⟩ := sides v c.start c.finish
  have h := gen_triangle g c.map (inc S) (c.arrow.cells.app _ v)
    ⟨a.trans r,b.trans c.tip,d.trans (legs S)⟩
  rw [← gen_comp] at h
  exact ⟨g,r,(mappingGen_eq_iff k _ _).mp h.symm⟩

theorem onto (i : ℤ) : Function.Surjective (homologyMap c.map i).hom :=
  surj_of_factors c.map (fun S => ⟨_,(c.factors S).choose_spec.2⟩) i

include c in
theorem criterion :
    IsColimitVertex (nerveDiagram X) (canonical X) ↔
      ∀ i, Function.Injective (homologyMap c.map i).hom := by
  have e := Transfer.criterion c.initial c.start c.finish
  rw [c.tip,Square.apex_quasiIso k,arrow_edge] at e
  rw [e,quasiIso_iff]
  apply forall_congr'
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap,← ModuleCat.mono_iff_injective]
  haveI : Epi (homologyMap c.map i) := (ModuleCat.epi_iff_surjective _).mpr (c.onto i)
  exact ⟨fun _ => inferInstance,fun _ => isIso_of_mono_of_epi _⟩

end Comparison

end GLCFoundations.FiniteSubcomplex
