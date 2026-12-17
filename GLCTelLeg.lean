import GLCTelInitial

/-! The canonical chain inclusions and the signed path of each actual mixed triangle. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
open Sums
open PathExtension EndpointPath
open scoped ZeroObject
variable {F : ℕ → Ch k} {f : ∀ j, F j ⟶ F (j+1)}
open CochainComplex HomologicalComplex
variable (f)

def arrowCell (g : X ⟶ Y) : Cell (point Y) X :=
  ⟨edge g,rfl,simplicialNerveVertices.injective rfl⟩

theorem via_edge (g : X ⟶ Y) (h : Y ⟶ Z) :
    Cell.via g (arrowCell h) = arrowCell (g ≫ h) := by
  apply Cell.injective
  apply Port.ext
  funext i
  have e : i = first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  subst i
  apply NatTrans.ext
  funext t p
  rw [Cell.via_read]
  change (pre g Z).app t ((eHomEquiv SSet h).app t PUnit.unit) =
    (eHomEquiv SSet (g ≫ h)).app t PUnit.unit
  rw [eHomEquiv_comp,pre,← ConeTrack.precomposition]
  rfl

theorem seed_col : (seed f).l.col = arrowCell (mappingCone.inr (diff f)) :=
  Cell.ext (ConeTrack.coneTriangle_faces k (diff f)).2.1

theorem node_leg (j : ℕ) : (seed f).node j = arrowCell (legMap f j) := by
  rw [Pairing.node,seed_col,via_edge]

abbrev triangleAt (j : ℕ) := (extract (cocone f) j).val

theorem triangle_eq (j : ℕ) : triangleAt f j = ((seed f).part j).val :=
  knit_gen (seed f).project j

theorem triangle_faces (j : ℕ) :
    (ambient k).δ 2 (triangleAt f j) = edge (f j) ∧
    (ambient k).δ 0 (triangleAt f j) = edge (legMap f (j+1)) ∧
    (ambient k).δ 1 (triangleAt f j) = edge (legMap f j) := by
  rw [triangle_eq]
  refine ⟨?_,?_,?_⟩
  · have e := ((seed f).part j).front
    rw [Span.base_zero] at e
    exact e
  · exact congrArg Cell.val (((seed f).dest j).trans (node_leg f _))
  have e := congrArg Cell.val (((seed f).source j).trans (node_leg f j))
  change (ambient k).map (seam 0).op _ = _ at e
  rw [seam_zero] at e
  exact e

abbrev actualTrack (j : ℕ) : (sHom (F j) (telescope f)) _⦋1⦌ :=
  (((extract (cocone f) j).film.run (first 0)).app (op ⦋1⦌) intervalFlag)

theorem track_formula (j : ℕ) : actualTrack f j =
    minus ((eHomEquiv SSet (legMap f j)).app (op ⦋1⦌) PUnit.unit)
      ((pre (inc F j) _).app (op ⦋1⦌) (ConeTrack.conePath k (diff f))) := by
  have e : extract (cocone f) j = (seed f).part j := Panel.ext (triangle_eq f j)
  unfold actualTrack
  rw [e,Pairing.part,Panel.make_film,Pairing.track,node_leg,seed_empty]
  change minus _ ((pre (inc F j) _).app (op ⦋1⦌)
    (minus (trianglePath (ConeTrack.coneTriangle k (diff f))) (nilAt _ _ _))) = _
  rw [minus_nil,ConeTrack.coneTriangle_path]
  rfl

end GLCFoundations.FieldStages.Weights.Telescope
