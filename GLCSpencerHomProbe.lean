import GLCSpencerHomTotal
import GLCProjectiveDeformClasses

/-! Shift the Hom total once for deformations and compare with the actual tensor by the square-zero coefficient line in degree −1. -/

namespace GLCSpencer.Compare
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

open GLCLaurent LaurentPolynomial
open GLC1.ProjectiveLine TwoChart Cech DeRham
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "L" => LaurentPolynomial k
local notation "A" => GLCPolynomialWeyl.finiteOrder k
local notation "B" => GLCLaurent.finiteOrder k
open CategoryTheory

abbrev operator := (Linearized.forgetComplex k).obj ((rawHom k)⟦(1 - -1 : ℤ)⟧)

def asShift : operator k ≅ (Linearized.forgetComplex k).obj ((totalHom k)⟦(1 : ℤ)⟧) :=
  (Linearized.forgetComplex k).mapIso
    ((shiftFunctorAdd' _ (1 : ℤ) 1 (1 - -1) (by decide)).app (rawHom k))

def signed : operator k ≅ (Linearized.signedAb k)⟦(1 - -1 : ℤ)⟧ :=
  (Linearized.forgetComplex k).mapIso
    ((CategoryTheory.shiftFunctor _ (1 - -1 : ℤ)).mapIso (Linearized.extend (comparison k))) ≪≫
      Linearized.shiftComparison k (1 - -1)

def toProbe : operator k ≅ Linearized.probe k (-1) :=
  signed k ≪≫ (Linearized.probeChain k (-1)).symm

theorem signed_middle (s : Mix k) :
    (signed k).hom.f (-1) s = (-edge k s.2, -forms k s.1) := rfl

theorem signed_terminal (u : HL k) : (signed k).hom.f 0 u = edge k u := rfl

theorem through {C Z V : CochainComplex AddCommGrp.{u} ℤ} (a : C ≅ V) (b : Z ≅ V)
    (x : C.X 0) : b.hom.f 0 ((a ≪≫ b.symm).hom.f 0 x) = a.hom.f 0 x := by
  have h := HomologicalComplex.congr_hom b.inv_hom_id 0
  rw [HomologicalComplex.comp_f,HomologicalComplex.id_f] at h
  exact CategoryTheory.congr_fun h (a.hom.f 0 x)

theorem probe_terminal (u : HL k) :
    (Linearized.probeChain k (-1)).hom.f 0 ((toProbe k).hom.f 0 u) = edge k u := by
  rw [toProbe,through,signed_terminal]

def terminal : (operator k).cycles 0 ≅ (operator k).X 0 :=
  (operator k).iCyclesIso 0 1 (ComplexShape.next_eq' _ rfl) (by
    change (Linearized.forgetModules k).map (Int.negOnePow (1 - -1) • (rawHom k).d 2 3) = 0
    rw [show (rawHom k).d 2 3 = 0 from
      CochainComplex.of_d _ _ (Cartier.Augmentation.square (source k)) 2,
      smul_zero,Functor.map_zero])

theorem terminal_value (u : HL k) :
    (operator k).iCycles 0 ((terminal k).inv u) = u :=
  CategoryTheory.congr_fun (terminal k).inv_hom_id u

end
end GLCSpencer.Compare
