import GLCSpencerHomProbe
import GLCSpencerHomComponents

/-! The upper generator of the actual overlap automorphism gives the published logarithmic class with positive residue. -/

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
open CategoryTheory HomologicalComplex

/-- Insert the e₁ summand, apply 1+b, project to εe₀ and augment. -/
def overlapMap : HL k :=
  (evalL k).comp ((LinearMap.snd (B) (B) (B)).comp
    ((twist k).hom.τ₂.hom.comp (LinearMap.inl (B) (B) (B))))

theorem overlap_one : readL k (overlapMap k) = T (-1) := by
  change evalL k (((twist k).hom.τ₂ ((1,0) : (B) × (B))).2) = _
  rw [twist_first]
  exact eval_mulL k _

theorem overlap_dlog : edge k (overlapMap k) = DeRham.dlog k := by
  apply (overlapCoordinate k).injective
  rw [coord_edge,overlap_one,DeRham.dlog,LinearEquiv.apply_symm_apply]

def overlapCycle : (operator k).cycles 0 := (terminal k).inv (overlapMap k)
def overlapClass : (operator k).homology 0 := (operator k).homologyπ 0 (overlapCycle k)

theorem map_cycle :
    cyclesMap (toProbe k).hom 0 (overlapCycle k) = Linearized.logarithmicCycle k (-1) := by
  apply (AddCommGrp.mono_iff_injective ((Linearized.probe k (-1)).iCycles 0)).mp
    (inferInstanceAs (Mono ((Linearized.probe k (-1)).iCycles 0)))
  apply (AddCommGrp.mono_iff_injective ((Linearized.probeChain k (-1)).hom.f 0)).mp
    (inferInstanceAs (Mono ((Linearized.probeChain k (-1)).hom.f 0)))
  have h : (Linearized.probe k (-1)).iCycles 0 (cyclesMap (toProbe k).hom 0 (overlapCycle k)) =
      (toProbe k).hom.f 0 ((operator k).iCycles 0 (overlapCycle k)) :=
    CategoryTheory.congr_fun (cyclesMap_i (toProbe k).hom 0) (overlapCycle k)
  rw [h,overlapCycle,terminal_value,probe_terminal,overlap_dlog,Linearized.shifted_log]

theorem map_class :
    homologyMap (toProbe k).hom 0 (overlapClass k) = Linearized.logarithmicClass k (-1) := by
  exact (CategoryTheory.congr_fun (homologyπ_naturality (toProbe k).hom 0) (overlapCycle k)).trans
    (congrArg ((Linearized.probe k (-1)).homologyπ 0) (map_cycle k))

theorem residue_one :
    (Linearized.readResidue k (-1)).hom (homologyMap (toProbe k).hom 0 (overlapClass k)) =
      (1 : k) := by
  rw [map_class]
  exact Linearized.logarithmic_read k (-1)

theorem overlap_nonzero : overlapClass k ≠ 0 := by
  intro h
  have e := map_class k
  rw [h,map_zero] at e
  exact Linearized.logarithmic_ne k (-1) e.symm

end
end GLCSpencer.Compare
