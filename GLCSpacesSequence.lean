import GLCSpacesCocone
import GLCReedyTest
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces
open CoherentNerve.Span (turn reverse turn_turn turn_comp clock)
open CoherentNerve.Right (arr)
open Cylinder (revTime revTime_map revTime_clock)
open EndpointPath (I)
open scoped Classical
variable {X Y Z : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}

open CoherentNerve
open FieldStages.Weights
open FieldStages.Weights.Telescope (naturals)
open SimplicialModule
variable {k : Type u} [Field k] (A : Ch k) {B D : Ch k}

abbrev fromSource := represent A (mappingSimplicialCategory_kan k A)
abbrev toSpaces : ambient k ⟶ nerve.{u} := onNerve (fromSource A)

def post (f : B ⟶ D) : (fromSource A).obj B ⟶ (fromSource A).obj D :=
  underlyingMap (FiberCone.push k A f)

theorem arrow_post (f : B ⟶ D) :
    CoherentNerve.arrow ((toSpaces A).app _ (edge f)) = post A f := by
  change MonoidalClosed.uncurry' (eHomEquiv SSet f ≫ action A B D) =
    underlyingMap (FiberCone.push k A f)
  rw [MonoidalClosed.uncurry',MonoidalClosed.uncurry_natural_left,action,
    MonoidalClosed.uncurry_curry]
  exact FiberCone.postcomposition k A f

theorem edge_post (f : B ⟶ D) : (toSpaces A).app _ (edge f) = edge (post A f) :=
  (edge_arrow _).symm.trans (congrArg edge (arrow_post A f))

open FieldStages.Weights.Telescope
open Coherent (obj chosen)
variable (d : naturals ⟶ ambient k) {i j : ℕ}

/-- The full coherent diagram obtained by mapping from A. -/
abbrev diagram := d ≫ toSpaces A

/-- The image of the actual telescope cocone, including its higher data. -/
abbrev cocone : (Cocones.under (diagram A d)) _⦋0⦌ :=
  (push (toSpaces A) d).app _ (chosen d)

theorem tip : (cocone A d).tip = Right.point ((fromSource A).obj (Coherent.apex d)) := by
  change (toSpaces A).app _ (chosen d).tip = _
  rw [Coherent.tip_eq]
  exact simplicialNerveVertices.injective rfl

theorem diagram_arrow (h : i ≤ j) :
    (diagram A d).app _ (Ordinal.interval h) = edge (post A (Coherent.arrowAt d h)) := by
  change (toSpaces A).app _ (Coherent.image d h) = _
  rw [Coherent.image_eq,edge_post]

theorem leg_post (i : ℕ) :
    (cocone A d).cells.app _ (Coherent.node i) = edge (post A (Coherent.leg d i)) := by
  change (toSpaces A).app _ (Coherent.actualLeg d i) = _
  rw [Coherent.leg_eq,edge_post]

abbrev triangle (h : i ≤ j) : nerve.{u} _⦋2⦌ :=
  (cocone A d).cells.app _ (Ordinal.interval h)

def path (h : i ≤ j) :
    (sHom ((fromSource A).obj (obj d i)) ((fromSource A).obj (Coherent.apex d))) _⦋1⦌ :=
  Right.move (congrArg (fromSource A).obj (Coherent.src d h))
    (congrArg (fromSource A).obj (Coherent.dst d h)) (trianglePath (triangle A d h))

theorem path_post (h : i ≤ j) :
    path A d h = (action A _ _).app (op ⦋1⦌) (Coherent.path d h) :=
  move_image (fromSource A) (Coherent.src d h) (Coherent.dst d h)
    (trianglePath (Coherent.cell d h))

end GLCFoundations.Spaces
