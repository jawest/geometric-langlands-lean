import GLCCoconeTest
import GLCCoconeMaps
import GLCPathBoundary

/-! # A simplex attachment where the two local last cocones cannot glue

Attach two triangles along their entire boundary. The track is visible
in the mixed simplex over the first edge, even after boundary restriction.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones
open Right (arr)
variable {p q r m n l : ℕ} {S K L : SSet.{u}}

open SimplicialModule.Boundary

theorem recover_triangle (d : Δ[2] ⟶ S) :
    ((∂Δ[2]).ι ≫ (lastCone d).cells).app (op ⦋1⦌) (face 2) = SSet.yonedaEquiv d := by
  change (lastCone d).cells.app _ (face (2 : Fin 3)).val = _
  rw [face_val]
  change S.map (both (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op
    (S.map (crush 2 0).op (SSet.yonedaEquiv d)) = _
  have e : both (SimplexCategory.δ 2) (𝟙 ⦋0⦌) ≫ crush 2 0 = 𝟙 ⦋2⦌ := by
    ext i : 3; fin_cases i <;> rfl
  rw [← FunctorToTypes.map_comp_apply,← op_comp,e,op_id,FunctorToTypes.map_id_apply]

theorem face_eval (x : S _⦋2⦌) (j : Fin 3) :
    ((∂Δ[2]).ι ≫ SSet.yonedaEquiv.symm x).app _ (face j) = S.δ j x := by
  change (SSet.yonedaEquiv.symm x).app _ (face j).val = _
  rw [face_val]
  rfl

namespace Rational
open Square.Rational
abbrev rim := (SSet.boundary.{1} 2).ι
def flat : (Δ[2] : SSet.{1}) ⟶ N := SSet.yonedaEquiv.symm (side 0)

theorem same_rim : rim ≫ triangleDiagram = rim ≫ flat := by
  apply SimplicialModule.Boundary.hom_ext
  intro j
  unfold rim triangleDiagram flat
  rw [face_eval,face_eval]
  fin_cases j
  · exact (side_faces 1).2.1.trans (side_faces 0).2.1.symm
  · exact (side_faces 1).2.2.trans (side_faces 0).2.2.symm
  exact (side_faces 1).1.trans (side_faces 0).1.symm

theorem distinct : side 1 ≠ side 0 := by
  intro e
  letI := mappingSimplicialCategory (A := ModuleCat.{0} ℚ) ℚ
  have aux {x y : N _⦋2⦌} (a : x = y) :
      HEq (trianglePath (C := SquareTotal.Ch ℚ) x) (trianglePath (C := SquareTotal.Ch ℚ) y) := by
    subst y; rfl
  have v : actualPath 1 = actualPath 0 := eq_of_heq (aux e)
  have h : coefficient 1 = coefficient 0 := by
    unfold coefficient
    rw [v]
  rw [coefficient_eq,coefficient_eq] at h
  exact one_ne_zero h

def doubleDiagram : CategoryTheory.Limits.pushout rim rim ⟶ N :=
  Limits.pushout.desc triangleDiagram flat same_rim

theorem left_triangle : Limits.pushout.inl rim rim ≫ doubleDiagram = triangleDiagram :=
  Limits.pushout.inl_desc _ _ _

theorem right_triangle : Limits.pushout.inr rim rim ≫ doubleDiagram = flat :=
  Limits.pushout.inr_desc _ _ _

/-- A failure of strict compatibility of these two chosen cocones, not
a nonexistence assertion for the colimit of the glued diagram. -/
theorem incompatible (x : (under doubleDiagram) _⦋0⦌)
    (l : (restrict _ left_triangle).app _ x = lastCone triangleDiagram)
    (r : (restrict _ right_triangle).app _ x = lastCone flat) : False := by
  have h : rim ≫ (lastCone triangleDiagram).cells = rim ≫ (lastCone flat).cells := by
    rw [← l,← r]
    change rim ≫ Limits.pushout.inl rim rim ≫ x.cells = rim ≫ Limits.pushout.inr rim rim ≫ x.cells
    rw [← Category.assoc,← Category.assoc,Limits.pushout.condition]
  have e := congrFun (NatTrans.congr_app h (op ⦋1⦌)) (face 2)
  unfold rim at e
  rw [recover_triangle,recover_triangle,triangleDiagram,flat,Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at e
  exact distinct e

end Rational
end GLCFoundations.CoherentNerve.Cocones
