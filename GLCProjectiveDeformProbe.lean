import GLCProjectiveDeformTensor
import GLCProjectiveDeformCycles

/-! A square-zero coefficient line in degree m gives the shift [1−m]. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Linearized
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open TwoChart Sections Cech DeRham
variable (k : Type u) [Field k]

open HomologicalComplex

def line_value (m : ℤ) : (line k m).X m ≅ ModuleCat.of k k :=
  singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (ModuleCat.of k k) (m + -m) (by omega)

theorem line_off (m i : ℤ) (h : i ≠ m) : IsZero ((line k m).X i) :=
  isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of k k) (i + -m) (by omega)

abbrev probe (m : ℤ) := (forgetComplex k).obj (withLine k m)

def probeChain (m : ℤ) : probe k m ≅ (signedAb k)⟦(1-m : ℤ)⟧ :=
  (forgetComplex k).mapIso (lineIso k m) ≪≫ shiftComparison k (1-m)

def firstCycle : AddCommGrp.of k ⟶ (signedAb k).cycles 0 :=
  (signedAb k).liftCycles ((forgetModules k).map (ModuleCat.ofHom (diagonal k)))
    1 (ComplexShape.next_eq' _ rfl) (by
      rw [show (signedAb k).d 0 1 = ((DeRham.total k).map (forgetModules k)).f
        from CochainComplex.of_d _ _ _ 0]
      change _ ≫ (forgetModules k).map (DeRham.total k).f = _
      rw [← Functor.map_comp, show ModuleCat.ofHom (diagonal k) ≫ (DeRham.total k).f = 0
        from ModuleCat.hom_ext (LinearMap.ext (diagonal_closed k)), Functor.map_zero])

theorem firstCycle_value (a : k) :
    (signedAb k).iCycles 0 (firstCycle k a) = diagonal k a := by
  have e : firstCycle k ≫ (signedAb k).iCycles 0 =
      (forgetModules k).map (ModuleCat.ofHom (diagonal k)) := by
    rw [firstCycle, liftCycles_i]
  exact CategoryTheory.congr_fun e a

end
end GLC1.ProjectiveLine.Linearized
