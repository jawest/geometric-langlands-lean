import GLCFilteredCountable
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J]
variable {X Y A B : Ch k} {D : J ⥤ Ch k} {t : Cocone D}
open Simplicial Opposite SimplicialCategory
open CoherentNerve CoherentNerve.Cocones
variable {n m : ℕ}

open FieldStages.Weights.Telescope.Idem

namespace Comparison
variable (c : Comparison D)
abbrev partialDiagram (W : (shape J).Subcomplex) (D : J ⥤ Ch k) := W.ι ≫ nerveDiagram D

def carried (W : (shape J).Subcomplex) (n : ℤ) (x : (apex c.source).homology n) : Prop :=
  ∃ a : (under (partialDiagram W D)) _⦋1⦌,
    IsColimitVertex _ ((under (partialDiagram W D)).δ 1 a) ∧
    (under (partialDiagram W D)).δ 0 a = (Cocones.restrict W.ι rfl).app _ c.source ∧
    ∃ X : Ch k, ∃ f : X ⟶ apex c.source, a.tip = edge f ∧
      ∃ y, (homologyMap f n).hom y = x

/-- Finite support in indexing objects and arrows. A window may have
nondegenerate simplices in unbounded dimensions. -/
def WindowSupport : Prop := ∀ n (x : (apex c.source).homology n),
    ∃ O F, c.carried (window O F) n x

theorem carried_of_leg (j : J) (W : (shape J).Subcomplex)
    (hj : vertex j ∈ W.obj (op ⦋0⦌)) (n : ℤ) (y : (D.obj j).homology n) :
    c.carried W n ((homologyMap (c.legMap j) n).hom y) := by
  let v : (W : SSet) _⦋0⦌ := ⟨vertex j,hj⟩
  obtain ⟨z,hz⟩ := piece D W
  obtain ⟨a,i,l⟩ := Square.initial_edge hz ((Cocones.restrict W.ι rfl).app _ c.source)
  let X : Ch k := simplicialNerveVertices z.tip
  obtain ⟨f,h⟩ := Transfer.chain_of_edge (X := X) (Y := apex c.source) a.tip
    ((congrArg ConeData.tip i).trans (simplicialNerveVertices.injective rfl))
    ((congrArg ConeData.tip l).trans (simplicialNerveVertices.injective rfl))
  obtain ⟨g,q⟩ := Transfer.chain_of_edge (X := D.obj j) (Y := X)
    (Transfer.leg v z) ((Transfer.namedLeg v z).src_eq.trans (simplicialNerveVertices.injective rfl))
    ((Transfer.namedLeg v z).tgt_eq.trans (simplicialNerveVertices.injective rfl))
  obtain ⟨u,b,d⟩ := Transfer.sides v i l
  have t := gen_triangle g f (c.legMap j) (a.cells.app _ v)
    ⟨u.trans q,b.trans h,d.trans (c.factors j).choose_spec.1⟩
  rw [← gen_comp] at t
  refine ⟨a,i.symm ▸ hz,l,X,f,h,(homologyMap g n).hom y,?_⟩
  rw [((mappingGen_eq_iff k _ _).mp t).some.homologyMap_eq,homologyMap_comp]
  rfl

variable [IsFiltered J]
include c in
theorem iff_windowSupport :
    IsColimitVertex (nerveDiagram D) (canonical D) ↔ c.WindowSupport := by
  rw [c.iff_covered]
  constructor
  · intro h n x
    obtain ⟨j,y,rfl⟩ := h n x
    refine ⟨{j},{label (𝟙 j)},c.carried_of_leg j _ ?_ n y⟩
    exact ⟨fun _ => Finset.mem_singleton_self _,fun _ _ _ => Finset.mem_singleton_self _⟩
  intro h n x
  obtain ⟨O,F,a,ha,ea,X,f,hf,y,rfl⟩ := h n x
  obtain ⟨p⟩ := window_cap O F
  let j := p.top.down.obj 0
  have hj : p.top = vertex j := ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have hg : (p.reach c.source).tip = edge (c.legMap j) := by
    change c.source.cells.app _ p.top = _
    rw [hj]
    exact (c.factors j).choose_spec.1
  obtain ⟨r,⟨b⟩⟩ := through ha (ea.trans (p.reach_end c.source).symm) hf hg
  refine ⟨j,(homologyMap r n).hom y,?_⟩
  rw [b.homologyMap_eq,homologyMap_comp]
  rfl

end Comparison

end GLCFoundations.FilteredField
