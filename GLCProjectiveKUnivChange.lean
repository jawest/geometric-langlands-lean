import GLCProjectiveKUnivLocal

/-! Transport relative derivations through genuine sheaf maps. A sheaf isomorphism preserves the chart coordinate bases. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.KUniversal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective
variable (k : Type u) [Field k]
local notation "K" => DualNumber k
local notation "A" => DualNumber k[X]
local notation "B" => DualNumber (LaurentPolynomial k)
local notation "V" => Spec (CommRingCat.of A)
local notation "Z" => space k
local notation "M₀" => ModuleCat.of A A
local notation "M₁" => ModuleCat.of B B
local notation "j" i => Spec.map (CommRingCat.ofHom (Effective.res k i))
local notation "ι" i => chart k i

variable {k} {M N : (space k).Modules} (d : Relative k M)

def Relative.map (f : M ⟶ N) : Relative k N where
  app U := (f.val.app (op U)).hom.toAddMonoidHom.comp (d.app U)
  res i a := by
    rename_i U W
    change f.val.app (op W) (d.app W _) = N.val.map i.op (f.val.app (op U) (d.app U _))
    rw [d.res, PresheafOfModules.naturality_apply]
  mul U a b := by
    change f.val.app _ (d.app U (a*b)) = b • f.val.app _ (d.app U a) + a • f.val.app _ (d.app U b)
    rw [d.mul, map_add, map_smul, map_smul]
  constant i U h c := by
    change f.val.app _ (d.app U _) = 0
    rw [d.constant, map_zero]

theorem Free.transport (h : Free d) (e : M ≅ N) : Free (d.map e.hom) := by
  intro i U hu
  have b := ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation.{u} (space k).ringCatSheaf (op U)).mapIso e).hom
  have a := b.comp (h i U hu)
  refine (congrArg Function.Bijective (funext ?_) : _ = _).mp a
  intro z
  exact (e.hom.val.app (op U)).hom.map_smul z _

end
end GLC1.ProjectiveLine.KUniversal
