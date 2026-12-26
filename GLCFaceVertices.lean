import GLCFaceTrim

/-! Triangles on an edge with the same second arrow have identical terminal observations. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.CoherentThree.Slice
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve CochainComplex CochainComplex.HomComplex ConeTrack ConeRotation
variable {k : Type u} [Field k] {A B T P : Ch k} {f : A ⟶ B} {g : B ⟶ T} {l : A ⟶ T}

open HigherRight MonoidalCategory PathExtension EndpointPath
open CoherentNerve.Cocones CoherentNerve.Cocones.Assembly
open CoherentNerve.Span (reverse turn clock)
open SimplicialModule
open FieldStages.Mapping (Space)
variable {K L : SSet.{u+1}}

local instance : SimplicialCategory (Ch k) := mappingSimplicialCategory k
variable {U V W Q : Ch k} {w : Track f g l}


namespace Moving
variable {p n : ℕ}

namespace EdgeWitness
variable (d : Frame T 1) (b : A ⟶ T)
  (h : SSet.yonedaEquiv d.base = edge b) {j : T ⟶ U} {l m : A ⟶ U}

include h in
theorem base (w : Track b j l) :
    (N k).map (front 1 0).op w.simplex = SSet.yonedaEquiv d.base := by
  have e : front 1 0 = SimplexCategory.δ 2 := by ext i : 3; fin_cases i <;> rfl
  rw [e,h]
  exact w.faces.1

def vertex (h : SSet.yonedaEquiv d.base = edge b) (w : Track b j l) :
    d.space U _⦋0⦌ :=
  ⟨Cocones.pack d.base w.simplex (base d b h w),by
    change (N k).map (back 1 0).op w.simplex = (N k).map _ (Right.point U)
    apply simplicialNerveVertices.injective
    rfl⟩

include h in
theorem read_vertex (w : Track b j l) :
    Cocones.read (vertex d b h w).val = w.simplex := read_pack d.base w.simplex (base d b h w)

include h in
theorem distinct (w : Track b j l) (v : Track b j m) (ne : l ≠ m) :
    vertex d b h w ≠ vertex d b h v := by
  intro a
  have t : w.simplex = v.simplex := by rw [← read_vertex d b h,← read_vertex d b h,a]
  have e : edge l = edge m := by rw [← w.faces.2.2,← v.faces.2.2,t]
  exact ne (edge_injective e)

theorem terminal_read (x : d.space U _⦋0⦌) :
    Cocones.read ((trim d.base (Right.point U)).app _ x).val =
      (N k).δ 0 (Cocones.read (n:=0) (d:=d.base) x.val) := by
  let a := SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)
  have e : both a (𝟙 ⦋0⦌) = SimplexCategory.δ 0 := by
    ext i : 3
    fin_cases i <;> rfl
  rw [show (N k).δ 0 (Cocones.read (n:=0) (d:=d.base) x.val) =
    (N k).map (both a (𝟙 ⦋0⦌)).op (Cocones.read (n:=0) (d:=d.base) x.val) by rw [e];rfl]
  exact FunctorToTypes.naturality _ _ x.val.cells a.op
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))

include h in
theorem equal (w : Track b j l) (v : Track b j m) :
    (d.observe U).app _ (vertex d b h w) =
      (d.observe U).app _ (vertex d b h v) := by
  have e : (trim d.base (Right.point U)).app (op ⦋0⦌) (vertex d b h w) =
      (trim d.base (Right.point U)).app (op ⦋0⦌) (vertex d b h v) := by
    apply Subtype.ext
    apply read_inj
    rw [terminal_read,terminal_read,read_vertex,read_vertex,w.faces.2.1,v.faces.2.1]
  exact congrArg ((d.frameIso U).hom.app (op ⦋0⦌)) e
end EdgeWitness

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
