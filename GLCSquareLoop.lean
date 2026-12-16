import GLCSquareScale
import GLCSquareCanonical

/-! # A rational family with the same boundary and diagonal edge -/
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

def path := assigned ℚ C z (scale t)

theorem path_read :
    (simplexRead ℚ line C 1).hom (path t) = t • mappingCone.inl z := by
  rw [path,assigned_read,scale_left]

theorem path_start : (sHom line C).δ 1 (path t) = homEquiv' _ _ (0 : line ⟶ C) := by
  rw [mappingSimplicialCategory_vertex ℚ,map_zero]
  exact (assigned_faces ℚ C z _).1

theorem path_end : (sHom line C).δ 0 (path t) = homEquiv' _ _ (z ≫ j) := by
  rw [mappingSimplicialCategory_vertex ℚ]
  have h := (assigned_faces ℚ C z (scale t)).2
  rw [scale_right] at h
  exact h

def side : N _⦋2⦌ := withPath z j (path t) (path_end t)

theorem side_faces :
    N.δ 2 (side t) = edge z ∧ N.δ 0 (side t) = edge j ∧
      N.δ 1 (side t) = edge (0 : line ⟶ C) :=
  withPath_faces z j (path t) (path_end t) _ (path_start t)

theorem seam_eq : N.δ 1 (side t) = N.δ 1 (zeroTriangle ℚ z) :=
  (side_faces t).2.2.trans (zeroTriangle_faces ℚ z).2.2.symm

def family : Diagram N := ConeTrack.glue (side t) (zeroTriangle ℚ z) (seam_eq t)

theorem triangles : lo (family t) = side t ∧ hi (family t) = zeroTriangle ℚ z :=
  glue_triangles _ _ (seam_eq t)

theorem boundary :
    Starts (family t) (edge z) (edge (0 : line ⟶ (0 : CochainComplex (ModuleCat ℚ) ℤ))) ∧
    Ends (family t) (edge j) (edge (0 : (0 : CochainComplex (ModuleCat ℚ) ℤ) ⟶ C)) ∧
    N.δ 1 (lo (family t)) = edge (0 : line ⟶ C) := by
  unfold Starts Ends
  rw [(triangles t).1,(triangles t).2]
  exact ⟨⟨(side_faces t).1,(zeroTriangle_faces ℚ z).1⟩,
    ⟨(side_faces t).2.1,(zeroTriangle_faces ℚ z).2.1⟩,(side_faces t).2.2⟩

def actualPath : (mappingModule ℚ line C) _⦋1⦌ :=
  trianglePath (C := CochainComplex (ModuleCat ℚ) ℤ) (side t)

theorem actual_eq : actualPath t = path t := trianglePath_withPath z j (path t) (path_end t)

theorem reads_lower :
    HEq (trianglePath (C := CochainComplex (ModuleCat ℚ) ℤ) (lo (family t))) (actualPath t) := by
  have aux {x y : N _⦋2⦌} (a : x = y) :
      HEq (trianglePath (C := CochainComplex (ModuleCat ℚ) ℤ) x)
        (trianglePath (C := CochainComplex (ModuleCat ℚ) ℤ) y) := by
    subst y; rfl
  exact aux (triangles t).1

def coefficient : ℚ :=
  let e := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
  let y := ((simplexRead ℚ line C 1).hom (actualPath t)).v 0 (-1) (by decide)
  let p := (mappingCone.fst z).1.v (-1) 0 (by decide)
  (e.inv ≫ y ≫ p ≫ e.hom).hom (1 : ℚ)

theorem coefficient_eq : coefficient t = t := by
  unfold coefficient
  dsimp only
  rw [actual_eq,path_read,Cochain.smul_v,Linear.smul_comp,
    mappingCone.inl_v_fst_v_assoc,Linear.comp_smul,Iso.inv_hom_id]
  change t * 1 = t
  exact mul_one _

end Rational
end GLCFoundations.Square
