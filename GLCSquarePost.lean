import GLCSquareLoop

/-! # Comparing the rational family by its last vertex -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite Simplicial
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.Square
open Cylinder CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under CoherentNerve.Reflection
namespace Rational
open HomologicalComplex CochainComplex CochainComplex.HomComplex Preadditive SimplicialCategory
open FiberCone.Cospan (line z)
open scoped ZeroObject
variable (t : ℚ)
local instance : SimplicialCategory (CochainComplex (ModuleCat.{0} ℚ) ℤ) :=
  mappingSimplicialCategory ℚ
open ConeTrack
open ConeRotation (constant constant_face strict_triangle)
local notation "j" => mappingCone.inr z

theorem canonical_end : (sHom line C).δ 0 (conePath ℚ z) = homEquiv' _ _ (z ≫ j) := by
  rw [mappingSimplicialCategory_vertex ℚ]
  exact conePath_tgt ℚ z

theorem canonical_start : (sHom line C).δ 1 (conePath ℚ z) = homEquiv' _ _ (0 : line ⟶ C) := by
  rw [mappingSimplicialCategory_vertex ℚ,map_zero]
  exact conePath_src ℚ z

theorem post_witness :
    ∃ a b, Post (ConeTrack.cocone ℚ z) (family t) a b ∧ tip a = edge (scale t) := by
  let u : line ⟶ (0 : CochainComplex (ModuleCat ℚ) ℤ) := 0
  let v : (0 : CochainComplex (ModuleCat ℚ) ℤ) ⟶ C := 0
  have x := FiberRotation.post_faces z j (scale t) _ canonical_end _ canonical_start
    _ (scale_right t) _ (post_conePath ℚ z (scale t)) (path_end t)
  have h : Three.post (scale t) (constant (u ≫ v)) = constant (u ≫ v) := by
    rw [ConeRotation.constant_post,Category.assoc,show v ≫ scale t = v from zero_comp]
  have y := FiberRotation.post_faces u v (scale t) _ (constant_face (u ≫ v) 0)
    _ (constant_face _ 1) v (show v ≫ scale t = v from zero_comp) _ h (constant_face _ 0)
  refine ⟨(FiberRotation.diagram z j (scale t) _ canonical_end).tetrahedron,
    (FiberRotation.diagram u v (scale t) _ (constant_face _ 0)).tetrahedron,
    ⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact x.2.1.trans ((congrArg (fun d => triangle d (scale t))
      (show u ≫ v = 0 from zero_comp)).symm.trans y.2.1.symm)
  · exact x.2.2.2.trans (cocone_triangles ℚ z).1.symm
  · exact y.2.2.2.trans ((strict_triangle u v).trans (cocone_triangles ℚ z).2.symm)
  · exact x.2.2.1.trans (triangles t).1.symm
  · exact y.2.2.1.trans ((strict_triangle u v).trans (triangles t).2.symm)
  exact (congrArg (N.δ 0) x.1).trans (triangle_faces j (scale t)).2.1

theorem family_pushout : IsPushout (family t) ↔ t ≠ 0 := by
  obtain ⟨a,b,h,e⟩ := post_witness t
  rw [pushout_test ℚ h (cone_pushout ℚ z),e]
  exact scale_iso t

end Rational
end GLCFoundations.Square
