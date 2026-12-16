import GLCNerveAssembly
import GLCFieldDgLocalization
import GLCDgConeContractibility

/-!
# Equivalences of edges in the coherent mapping nerve

For an edge in a simplicial set we use its actual morphism in Mathlib's
`SSet.hoFunctor`. We also exhibit the inverse edge and the two coherent
triangles with degenerate long sides. In the field model these two tests
are each equivalent to the chain map being a quasi-isomorphism.
-/

open CategoryTheory Simplicial Opposite
open scoped ReflQuiver
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations
namespace NerveEdge

variable {S : SSet.{u}}

/-- Explicit two-sided inverse data for an actual 1-simplex. -/
structure InverseTriangles (a : S _⦋1⦌) where
  inverse : S _⦋1⦌
  left : S _⦋2⦌
  right : S _⦋2⦌
  left_faces : S.δ 2 left = a ∧ S.δ 0 left = inverse ∧ S.δ 1 left = S.σ 0 (S.δ 1 a)
  right_faces : S.δ 2 right = inverse ∧ S.δ 0 right = a ∧ S.δ 1 right = S.σ 0 (S.δ 0 a)

theorem InverseTriangles.endpoints {a : S _⦋1⦌} (w : InverseTriangles a) :
    S.δ 1 w.inverse = S.δ 0 a ∧ S.δ 0 w.inverse = S.δ 1 a := by
  have h (t : S _⦋2⦌) : S.δ 0 (S.δ 2 t) = S.δ 1 (S.δ 0 t) :=
    S.δ_comp_δ_apply (i := 0) (j := 1) (by decide) t
  constructor
  · simpa only [w.left_faces.1, w.left_faces.2.1] using (h w.left).symm
  · simpa only [w.right_faces.1, w.right_faces.2.1] using h w.right

private abbrev V (S : SSet.{u}) := (SSet.truncation 2).obj S
private abbrev Vertices (S : SSet.{u}) := SSet.OneTruncation₂ (V S)
private abbrev pathsToHo (S : SSet.{u}) : Paths (Vertices S) ⥤ SSet.hoFunctor.obj S :=
  Cat.FreeRefl.quotientFunctor _ ⋙ SSet.Truncated.HomotopyCategory.quotientFunctor _

abbrev vertexClass (S : SSet.{u}) (x : S _⦋0⦌) : SSet.hoFunctor.obj S :=
  (pathsToHo S).obj x

private def gen {x y : Vertices S} (a : x ⟶ y) :
    (pathsToHo S).obj x ⟶ (pathsToHo S).obj y := (pathsToHo S).map a.toPath

/-- The generator in the two path quotients of Mathlib's homotopy category. -/
def edgeClass (a : S _⦋1⦌) : vertexClass S (S.δ 1 a) ⟶ vertexClass S (S.δ 0 a) :=
  gen (S := S) (x := S.δ 1 a) (y := S.δ 0 a) ⟨a,rfl,rfl⟩

private theorem gen_id (x : Vertices S) : gen (𝟙rq x) = 𝟙 _ :=
  congrArg (SSet.Truncated.HomotopyCategory.quotientFunctor (V S)).map
    (CategoryTheory.Quotient.sound _ (Cat.FreeReflRel.mk (X := x)))

private theorem gen_triangle {x y : Vertices S} (a : x ⟶ y) (b : y ⟶ x) (t : S _⦋2⦌)
    (h : S.δ 2 t = a.edge ∧ S.δ 0 t = b.edge ∧ S.δ 1 t = S.σ 0 x) :
    gen a ≫ gen b = 𝟙 _ := by
  refine Eq.trans ?_ (gen_id x)
  exact (CategoryTheory.Quotient.sound _ (SSet.Truncated.HoRel₂.mk' (V := V S) t
    a b (𝟙rq x) h.1.symm h.2.1.symm h.2.2.symm)).symm

/-- The two triangles certify that the edge class is invertible. -/
theorem InverseTriangles.isIso {a : S _⦋1⦌} (w : InverseTriangles a) :
    IsIso (edgeClass a) := by
  let x : Vertices S := S.δ 1 a
  let y : Vertices S := S.δ 0 a
  let f : x ⟶ y := ⟨a,rfl,rfl⟩
  let g : y ⟶ x := ⟨w.inverse,w.endpoints.1,w.endpoints.2⟩
  exact ⟨⟨gen g, gen_triangle f g w.left w.left_faces,
    gen_triangle g f w.right w.right_faces⟩⟩

private theorem isIso_gen {x y : Vertices S} (a : x ⟶ y) :
    IsIso (edgeClass (S := S) a.edge) ↔ IsIso (gen a) := by
  obtain ⟨b,rfl,rfl⟩ := a
  rfl

end NerveEdge

namespace CoherentNerve
variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  {X Y : C}

theorem edgeClass_isIso_iff (f : X ⟶ Y) :
    IsIso (NerveEdge.edgeClass (edge f)) ↔ IsIso (gen f) :=
  NerveEdge.isIso_gen (S := SimplicialNerve C) (qedge f)

theorem edge_id (X : C) :
    edge (𝟙 X) = (SimplicialNerve C).σ 0 (vertex X) := by
  let d := (SimplicialNerve C).σ 0 (vertex X)
  have hd : arrow d = 𝟙 X := by
    change (eHomEquiv SSet).symm (eId SSet X) = 𝟙 X
    rw [← eHomEquiv_id, Equiv.symm_apply_apply]
  exact (congrArg edge hd.symm).trans (edge_arrow d)

end CoherentNerve

open CoherentNerve

section LinearModel
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  {X Y : CochainComplex A ℤ}
local notation "KQ" => HomotopyCategory.quotient A (ComplexShape.up ℤ)

/-- Reflection of invertibility along the comparison, on the original edge. -/
theorem mappingEdge_isIso_iff (f : X ⟶ Y) :
    letI := mappingSimplicialCategory (A := A) k
    IsIso (NerveEdge.edgeClass (edge f)) ↔ IsIso ((KQ).map f) := by
  letI := mappingSimplicialCategory (A := A) k
  haveI := reflectsIsomorphisms_of_full_and_faithful (mappingHo (A := A) k)
  rw [edgeClass_isIso_iff, ← isIso_iff_of_reflects_iso (gen f) (mappingHo (A := A) k),
    mappingHo_gen]

/-- Keep both prescribed maps. The homotopies run from the composites to
the identities, whereas the paths in coherent triangles start at the long side. -/
def mappingInverseTriangles (f : X ⟶ Y) (g : Y ⟶ X)
    (h₁ : Homotopy (f ≫ g) (𝟙 X)) (h₂ : Homotopy (g ≫ f) (𝟙 Y)) :
    letI := mappingSimplicialCategory (A := A) k
    NerveEdge.InverseTriangles (edge f) := by
  letI := mappingSimplicialCategory (A := A) k
  let S := SimplicialNerve (CochainComplex A ℤ)
  have u := (homotopy_iff_mappingEdge k (𝟙 X) (f ≫ g)).mp ⟨h₁.symm⟩
  have v := (homotopy_iff_mappingEdge k (𝟙 Y) (g ≫ f)).mp ⟨h₂.symm⟩
  have hl := withPath_faces f g u.choose u.choose_spec.2 (𝟙 X) u.choose_spec.1
  have hr := withPath_faces g f v.choose v.choose_spec.2 (𝟙 Y) v.choose_spec.1
  have hs : S.δ 1 (edge f) = vertex X := (qedge f).src_eq
  have ht : S.δ 0 (edge f) = vertex Y := (qedge f).tgt_eq
  exact ⟨edge g, withPath f g u.choose u.choose_spec.2, withPath g f v.choose v.choose_spec.2,
    ⟨hl.1, hl.2.1, hl.2.2.trans ((edge_id X).trans (congrArg (S.σ 0) hs.symm))⟩,
    ⟨hr.1, hr.2.1, hr.2.2.trans ((edge_id Y).trans (congrArg (S.σ 0) ht.symm))⟩⟩

theorem mappingEdge_triangles_iff (f : X ⟶ Y) :
    letI := mappingSimplicialCategory (A := A) k
    Nonempty (NerveEdge.InverseTriangles (edge f)) ↔ IsIso (NerveEdge.edgeClass (edge f)) := by
  letI := mappingSimplicialCategory (A := A) k
  refine ⟨fun w => w.some.isIso, fun h => ?_⟩
  let e := homotopyEquivOfIsIsoQuotientMap f ((mappingEdge_isIso_iff k f).mp h)
  exact ⟨mappingInverseTriangles k f e.inv e.homotopyHomInvId e.homotopyInvHomId⟩

end LinearModel

section FieldModel
variable (k : Type u) [Field k] {X Y : CochainComplex (ModuleCat.{u} k) ℤ}

theorem fieldEdge_isIso_iff (f : X ⟶ Y) :
    letI := mappingSimplicialCategory (A := ModuleCat.{u} k) k
    IsIso (NerveEdge.edgeClass (edge f)) ↔ QuasiIso f := by
  letI := mappingSimplicialCategory (A := ModuleCat.{u} k) k
  refine (mappingEdge_isIso_iff k f).trans ⟨fun h => ?_, fun _ =>
    fieldQuasiIso_homotopyCategory_isIso f⟩
  let e := homotopyEquivOfIsIsoQuotientMap f h
  exact inferInstanceAs (QuasiIso e.hom)

/-- Chosen inverse and both witness triangles for a field quasi-isomorphism. -/
def fieldEdgeInverse (f : X ⟶ Y) [QuasiIso f] :
    letI := mappingSimplicialCategory (A := ModuleCat.{u} k) k
    NerveEdge.InverseTriangles (edge f) :=
  let e := fieldQuasiIsoHomotopyEquiv f
  mappingInverseTriangles k f e.inv e.homotopyHomInvId e.homotopyInvHomId

theorem fieldEdgeInverse_inverse (f : X ⟶ Y) [QuasiIso f] :
    letI := mappingSimplicialCategory (A := ModuleCat.{u} k) k
    (fieldEdgeInverse k f).inverse = edge (fieldQuasiIsoHomotopyEquiv f).inv := rfl

theorem fieldEdge_triangles_iff (f : X ⟶ Y) :
    letI := mappingSimplicialCategory (A := ModuleCat.{u} k) k
    Nonempty (NerveEdge.InverseTriangles (edge f)) ↔ QuasiIso f :=
  (mappingEdge_triangles_iff k f).trans (fieldEdge_isIso_iff k f)

/-- Both tests on an arbitrary 1-simplex of the field mapping nerve. -/
theorem fieldNerveEdge_iff (a : (mappingNerve (A := ModuleCat.{u} k) k) _⦋1⦌) :
    letI := mappingSimplicialCategory (A := ModuleCat.{u} k) k
    (IsIso (NerveEdge.edgeClass a) ↔ QuasiIso (arrow a)) ∧
    (Nonempty (NerveEdge.InverseTriangles a) ↔ QuasiIso (arrow a)) := by
  letI := mappingSimplicialCategory (A := ModuleCat.{u} k) k
  have h := fieldEdge_isIso_iff k (arrow a)
  have t := fieldEdge_triangles_iff k (arrow a)
  rw [edge_arrow] at h t
  exact ⟨h, t⟩

end FieldModel
end GLCFoundations
