import GLCProjectiveDeformPoint

/-! The two distinguished classes for a coefficient line in any cochain degree. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Linearized
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open TwoChart Sections Cech DeRham
variable (k : Type u) [Field k]

/-- The constant gauge 1 in both charts. -/
def automorphismCycle (m : ℤ) : (probe k m).cycles (m-1) :=
  representative (probeChain k m) (m-1) 0 (by omega) (firstCycle k 1)

def automorphismClass (m : ℤ) : (probe k m).homology (m-1) :=
  (probe k m).homologyπ (m-1) (automorphismCycle k m)

theorem automorphism_read (m : ℤ) :
    (evaluateGauge k m).hom (automorphismClass k m) = (1 : k) := by
  change (RegularDR.evaluation k).hom
    ((probeGroup k m (m-1) 0 (by omega)).hom ((probe k m).homologyπ _
      (representative (probeChain k m) (m-1) 0 (by omega) (firstCycle k 1)))) = _
  rw [probe_cycle, RegularDR.evaluation_cycle, firstCycle_value, Rigid.augment]

theorem automorphism_ne (m : ℤ) : automorphismClass k m ≠ 0 := by
  intro h
  have e := automorphism_read k m
  rw [h, map_zero] at e
  exact zero_ne_one e

/-- The overlap obstruction dX/X is in degree m+1. -/
def logarithmicCycle (m : ℤ) : (probe k m).cycles (m+1) :=
  representative (probeChain k m) (m+1) 2 (by omega)
    ((RegularDR.terminalCycles k).inv (DeRham.dlog k))

def logarithmicClass (m : ℤ) : (probe k m).homology (m+1) :=
  (probe k m).homologyπ (m+1) (logarithmicCycle k m)

theorem logarithmic_image (m : ℤ) :
    (probeGroup k m (m+1) 2 (by omega)).hom (logarithmicClass k m) =
      RegularDR.logarithm k :=
  probe_cycle k m (m+1) 2 (by omega) ((RegularDR.terminalCycles k).inv (DeRham.dlog k))

theorem logarithmic_read (m : ℤ) :
    (readResidue k m).hom (logarithmicClass k m) = (1 : k) :=
  (congrArg (RegularDR.residue k).hom (logarithmic_image k m)).trans
    (RegularDR.residue_logarithm k)

theorem logarithmic_ne (m : ℤ) : logarithmicClass k m ≠ 0 := by
  intro h
  have e := logarithmic_read k m
  rw [h, map_zero] at e
  exact zero_ne_one e

theorem ordinary_gauge :
    (probeChain k 0).hom.f (-1) ((probe k 0).iCycles (-1) (automorphismCycle k 0)) =
      diagonal k 1 :=
  (CategoryTheory.congr_fun (representative_i (probeChain k 0) (-1) 0 (by decide))
    (firstCycle k 1)).trans (firstCycle_value k 1)

theorem shifted_log :
    (probeChain k (-1)).hom.f 0 ((probe k (-1)).iCycles 0 (logarithmicCycle k (-1))) =
      DeRham.dlog k := by
  have e : (RegularDR.terminalCycles k).inv ≫ (signedAb k).iCycles 2 = 𝟙 _ :=
    (RegularDR.terminalCycles k).inv_hom_id
  exact (CategoryTheory.congr_fun (representative_i (probeChain k (-1)) 0 2 (by decide))
    ((RegularDR.terminalCycles k).inv (DeRham.dlog k))).trans
      (CategoryTheory.congr_fun e (DeRham.dlog k))

end
end GLC1.ProjectiveLine.Linearized
