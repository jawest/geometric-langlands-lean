import GLCFilteredClassLift
import GLCFilteredExhaust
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

open Assembly Assembly.Union FieldStages.Weights.Telescope
variable {T : Tower (shape J)} {G : T.Steps (nerveDiagram D)}

abbrev beam (z : G.Witness 0) (i : ℕ) : T.U (nerveDiagram D) i _⦋1⦌ :=
  (G.leg i).app (op ⦋0⦌) z

theorem starts (z : G.Witness 0) (i : ℕ) :
    (T.U (nerveDiagram D) i).δ 1 (beam z i) = G.x i := by
  refine Eq.trans (source_zero (beam z i)).symm ?_
  exact (source_diag (n := 0) (X := T.U (nerveDiagram D) i) (z.tile i)).trans
    ((congrArg ((T.U (nerveDiagram D) i).δ 1)
      ((first_edge _).symm.trans (z.front i))).trans (G.start i))

theorem arrives (z : G.Witness 0) (h : ∀ i, (z.tile i).tip = triangleAt G.change i)
    (e : Y = telescope G.change) (n : ℤ) (x : Y.homology n) :
    ∃ i, ∃ f : G.obj i ⟶ Y, (beam z i).tip = edge f ∧
      ∃ y, (homologyMap f n).hom y = x := by
  subst Y
  obtain ⟨i,y,q⟩ := telescope_lift G.change n x
  refine ⟨i,legMap G.change i,?_,y,q⟩
  unfold beam Tower.Steps.leg
  change ((Span.Under.drop (Span.Under.D (T.U (nerveDiagram D) i))).app
    (op ⦋0⦌) (z.tile i)).tip = _
  rw [Span.Under.seam_app,Span.seam_zero]
  change (ambient k).δ 1 (z.tile i).tip = _
  rw [h]
  exact (triangle_faces G.change i).2.2

/-- Every tower of restrictions with an internal cap at each level covers
the apex of the union, via genuine triangles in the restricted undercategories. -/
theorem covered_from_tower (z : G.Witness 0)
    (ht : (G.toUnion.app (op ⦋0⦌) z).tip = Right.point (telescope G.change))
    (h : ∀ i, (z.tile i).tip = triangleAt G.change i)
    (cap : ∀ i, Nonempty (EndCap (T.dom i).ι)) (c : Comparison D)
    (eq : c.source = G.toUnion.app (op ⦋0⦌) z) : c.Covered := by
  intro n x
  have e : apex c.source = telescope G.change :=
    congrArg (fun t => simplicialNerveVertices (C := Ch k) t)
      ((congrArg ConeData.tip eq).trans ht)
  obtain ⟨i,f,hf,y,rfl⟩ := arrives z h e n x
  obtain ⟨p⟩ := cap i
  let j := p.top.down.obj 0
  have hj : p.top = vertex j := ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have hg : (p.reach c.source).tip = edge (c.legMap j) := by
    change c.source.cells.app _ p.top = _
    rw [hj]
    exact (c.factors j).choose_spec.1
  have ha : IsColimitVertex _ ((T.U (nerveDiagram D) i).δ 1 (beam z i)) := by
    rw [starts]
    exact G.initial i
  have hb := (G.tail_eq z i).symm.trans
    ((congrArg ((T.view (nerveDiagram D) i).app _) eq.symm).trans (p.reach_end c.source).symm)
  obtain ⟨r,⟨b⟩⟩ := through ha hb hf hg
  refine ⟨j,(homologyMap r n).hom y,?_⟩
  rw [b.homologyMap_eq,homologyMap_comp]
  rfl

end GLCFoundations.FilteredField
