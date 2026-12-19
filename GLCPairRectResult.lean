import GLCPairRectCone
import GLCPairRectRecover
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PairRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

local notation "N" => LinearPost.nerve k
variable {d : K.{u+1} ⟶ LinearPost.nerve k} (c : ConeData d 0)

theorem strict_edge (b : Bool) : (newDiagram c).app _ (generator b) =
    edge (first (cell c b)) := by
  rw [← base_edge (newCocone c),new_cell]
  exact (triangle_faces _ _).1

/-- Recovery is joint in the two branches and retains the path data. -/
theorem readout (b : Bool) :
    let T := cell c b
    (newDiagram c).app _ (generator b) = edge (first T) ∧
    edge (first T ≫ proj (short12 T)) = d.app _ (generator b) ∧
    pre (first T) (walk (short12 T)) = trianglePath T ∧
    (N).δ 1 (cell (newCocone c) b) = (N).δ 1 T ∧ IsIso (gen (proj (short12 T))) := by
  refine ⟨strict_edge c b,?_,(edges _).2.2,?_,proj_iso _⟩
  · rw [(edges _).1,← base_edge c]
    exact edge_arrow _
  rw [new_cell]
  exact long_eq _

theorem separate (e : cell c false ≠ cell c true) :
    (newDiagram c).app _ (generator false) ≠ (newDiagram c).app _ (generator true) := by
  rw [strict_edge,strict_edge]
  exact fun h => e (faithful (overlap_edges c false true).1 h)

/-- The replaced base is the ordinary parallel-pair functor, with a
single strict cofork. The two triangles determine the full cocone by
`detect`. -/
theorem strict_cofork :
    ∃ (X Y Z : Obj k) (j l : X ⟶ Y) (g : Y ⟶ Z), j ≫ g = l ≫ g ∧
      newDiagram c = strictPair j l ∧
      cell (newCocone c) false = triangle j g ∧ cell (newCocone c) true = triangle l g := by
  obtain ⟨a,b⟩ := overlap_edges (newCocone c) false true
  rw [new_cell,new_cell] at a b
  let T := cell c false
  let U := cell c true
  obtain ⟨l,e,v⟩ := match_pair (first T) (first U) (start (short12 T)) (start (short12 U)) a b
  have r : cell (newCocone c) true = triangle l (start (short12 T)) := (new_cell c true).trans v
  refine ⟨_,_,_,first T,l,start (short12 T),e,?_,new_cell c false,r⟩
  apply detect
  intro i
  rw [strictPair_edge]
  cases i
  · exact strict_edge c false
  rw [← base_edge (newCocone c),r]
  exact (triangle_faces _ _).1

theorem comparison :
    atTime _ 0 ≫ compare c = (newCocone c).cells ∧
    atTime _ 1 ≫ compare c = c.cells ∧ compare c ≫ apex N 0 = Cocones.fixed _ c.tip ∧
    (newCocone c).tip = c.tip :=
  ⟨rfl,finish c,tip_fixed c,rfl⟩

end GLCFoundations.PairRect
