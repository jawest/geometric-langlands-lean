import GLCEnvelopeIso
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

abbrev close (X : Ch k) := reflective (coord X) (support X) enlarge recover

abbrev down (X : Ch k) : full X ⟶ under (Direct.diagram (pieces X)) :=
  Cocones.restrict (Envelope.index (coord X)) rfl

theorem down_covers (X : Ch k) : Cocones.Assembly.Covers (down X) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  exact Envelope.covers (close X) rfl

abbrev smallCone (X : Ch k) : Direct.Data (pieces X) 0 :=
  Discard.along (compare X).inv (Direct.root (F X))

abbrev leg (X : Ch k) (s : Finset (Label X)) :=
  readback X s ≫ FiniteSupport.inc (F X) s

theorem small_initial (X : Ch k) : IsColimitVertex (Direct.diagram (pieces X)) (smallCone X) := by
  letI : SSet.Quasicategory (SimplicialNerve (Ch k)) := mappingNerve_quasicategory k
  exact Discard.transfer (compare X).inv (compare X).hom (assemble_readback X)
    (Discard.still (𝟙 _)) (fun _ _ => rfl) (by
      intro s t
      change Discard.constAt (𝟙 _) t = Discard.constAt (readback X s ≫ assemble X s) t
      rw [readback_assemble]) _ (Direct.colimit (F X))

theorem small_perfect (X A : Ch k) (h : PerfectNerve.Good A) :
    IsColimitVertex (Direct.diagram (pieces X) ≫ Spaces.toSpaces A)
      (Spaces.applyCone (Spaces.toSpaces A) (smallCone X)) :=
  Discard.map_transfer A (compare X).inv (compare X).hom (assemble_readback X)
    (Discard.still (𝟙 _)) (fun _ _ => rfl) (by
      intro s t
      change Discard.constAt (𝟙 _) t = Discard.constAt (readback X s ≫ assemble X s) t
      rw [readback_assemble]) _ (Direct.preserved (F X) A h).2

theorem small_legs (X : Ch k) (s : Finset (Label X)) :
    (smallCone X).cells.app _ (FiniteSupport.vertex s) = edge (leg X s) := by
  let d := ComposableArrows.mk₀ s
  let c := smallCone X
  refine Discard.edge_detect (Direct.raw c d) (leg X s) (Direct.src c d (first 0))
    (Direct.dst c d (first 0)) ?_
  intro t x
  have e : (sides x).2 = Span.direct t := by
    apply flags_ext
    intro i
    ext z
    obtain ⟨z⟩ := z
    fin_cases z
    · exact iff_of_true (((sides x).2.obj i).left) ((Span.direct t).obj i).left
    exact iff_of_true (((sides x).2.obj i).right) ((Span.direct t).obj i).right
  rw [← splice_sides x,e]
  let u := (sides x).1
  have a := Discard.along_run (compare X).inv (Direct.root (F X)) (first 0) d (first 0) u (Span.direct t)
  exact a.trans ((congrArg (fun y => Discard.comp (Discard.constAt ((compare X).inv.app s) t) y)
    (Direct.track_root (F X) d u)).trans (Discard.strict_pair _ _))

end GLCFoundations.FiniteSubcomplex.Envelope
