import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-! Integral test sheaf and global sections. Work in the standard Ext universe without assuming a small injective resolution. -/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace GLC1.ProjectiveLine.Cohomology
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 90000

open Abelian
abbrev Ab (X : TopCat.{u}) := Sheaf (Opens.grothendieckTopology X) AddCommGrp.{u}

scoped instance extSize (X : TopCat.{u}) : HasExt.{u+1} (Ab X) :=
  HasExt.standard _

abbrev integers (X : TopCat.{u}) : Ab X :=
  (constantSheaf (Opens.grothendieckTopology X) AddCommGrp.{u}).obj
    (AddCommGrp.of (ULift.{u} ℤ))

variable {X : TopCat.{u}}
abbrev Global (F : Ab X) := ↑(F.val.obj (op ⊤))
abbrev H (F : Ab X) (n : ℕ) := Sheaf.H.{u+1} F n

def eval (F : Ab X) : (integers X ⟶ F) ≃+ Global F where
  toEquiv := ((constantSheafAdj (Opens.grothendieckTopology X) AddCommGrp.{u}
    (isTerminalTop (α := Opens X))).homEquiv _ _).trans
      (ConcreteCategory.homEquiv.trans (AddMonoidHom.fromULiftIntEquiv _))
  map_add' f g := by
    change ((constantSheafAdj (Opens.grothendieckTopology X) AddCommGrp.{u}
      (isTerminalTop (α := Opens X))).homEquiv _ _ (f + g)) (ULift.up 1) = _
    rw [Adjunction.homEquiv_unit]
    rfl

theorem eval_comp {F G : Ab X} (f : integers X ⟶ F) (g : F ⟶ G) :
    eval G (f ≫ g) = g.val.app (op ⊤) (eval F f) := by
  change ((constantSheafAdj (Opens.grothendieckTopology X) AddCommGrp.{u}
    (isTerminalTop (α := Opens X))).homEquiv _ _ (f ≫ g)) (ULift.up 1) = _
  rw [Adjunction.homEquiv_naturality_right]
  rfl

def degreeZero (F : Ab X) : H F 0 ≃+ Global F :=
  Ext.addEquiv₀.trans (eval F)

end
end GLC1.ProjectiveLine.Cohomology
