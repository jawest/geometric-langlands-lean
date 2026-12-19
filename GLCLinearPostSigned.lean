import GLCLinearPostCocone
import GLCSquareLoop
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.LinearPost
open scoped Classical Spaces TensorProduct
open SimplicialModule (underlying)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}

open scoped FieldStages.Weights
open CoherentNerve CoherentNerve.Cocones

namespace Signed
open Square.Rational (N C side side_faces actualPath coefficient_eq)
open FiberCone.Cospan (line z)

abbrev diagram : Δ[1] ⟶ N := SSet.yonedaEquiv.symm (edge z)

def cone (a : ℚ) : ConeData diagram 0 :=
  pack diagram (side a) (by
    unfold diagram
    rw [Equiv.apply_symm_apply,show front 1 0 = SimplexCategory.δ (2 : Fin 3)
      from by ext i : 3; fin_cases i <;> rfl]
    exact (side_faces a).1)

abbrev mapped (a : ℚ) : ConeData (diagram ≫ toModules line) 0 :=
  (lift line diagram).app (op ⦋0⦌) (cone a)

abbrev cell (a : ℚ) : (nerve ℚ) _⦋2⦌ := Cocones.read (mapped a)

theorem cell_eq (a : ℚ) : cell a = (toModules line).app _ (side a) := by
  change SSet.yonedaEquiv ((cone a).cells ≫ Spaces.applyMixed (toModules line) 0) = _
  rw [SSet.yonedaEquiv_comp]
  exact congrArg ((toModules line).app (op ⦋2⦌)) (read_pack (n:=0) diagram (side a) _)

theorem boundary (a b : ℚ) (i : Fin 3) :
    (nerve ℚ).δ i (cell a) = (nerve ℚ).δ i (cell b) := by
  have e : N.δ i (side a) = N.δ i (side b) := by
    fin_cases i
    · exact (side_faces a).2.1.trans (side_faces b).2.1.symm
    · exact (side_faces a).2.2.trans (side_faces b).2.2.symm
    exact (side_faces a).1.trans (side_faces b).1.symm
  rw [cell_eq,cell_eq]
  exact (congrFun ((toModules line).naturality (SimplexCategory.δ i).op) _).symm.trans
    ((congrArg ((toModules line).app _) e).trans
      (congrFun ((toModules line).naturality (SimplexCategory.δ i).op) _))

theorem same_tip (a b : ℚ) : (mapped a).tip = (mapped b).tip := by
  rw [← read_tip,← read_tip,show back 1 0 =
    SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3)
    from by ext i : 3;fin_cases i;rfl,op_comp,FunctorToTypes.map_comp_apply,
    FunctorToTypes.map_comp_apply]
  exact congrArg ((nerve ℚ).δ 0) (boundary a b 0)

abbrev track (a : ℚ) : (hom (M line line) (M line C)) _⦋1⦌ :=
  trianglePath ((toModules line).app _ (side a))

def extracted (a : ℚ) : (M line C) _⦋1⦌ :=
  atMap (track a) (𝟙 (op ⦋1⦌)) ((eId SSet line).app _ PUnit.unit)

theorem extract_eq (a : ℚ) : extracted a = actualPath a :=
  recovers line C (actualPath a)

def coefficient (a : ℚ) : ℚ :=
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
  let y := ((simplexRead ℚ line C 1).hom (extracted a)).v 0 (-1) (by decide)
  let p := (CochainComplex.mappingCone.fst z).1.v (-1) 0 (by decide)
  (e.inv ≫ y ≫ p ≫ e.hom).hom (1 : ℚ)

theorem trace (a : ℚ) : coefficient a = a := by
  unfold coefficient
  rw [extract_eq]
  exact coefficient_eq a

end Signed

end GLCFoundations.LinearPost
