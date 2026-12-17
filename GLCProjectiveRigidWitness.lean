import GLCProjectiveRigidShift

/-! The residue witness starts at the actual overlap form and passes through cycles and homology before shifting. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Rigid
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open Polynomial TwoChart DeRham Cech Sections
variable (k : Type u) [Field k]
local notation "δ₀" => sectionDifference k 0
local notation "δ₁" => sectionDifference k (-2)
open scoped ZeroObject
open Cartier.Augmentation
local notation "V" => ModuleCat.of k k
local notation "Z" => nullModule k
open HomologicalComplex CochainComplex.ShiftSequence
local notation "K" => window (based k)
local notation "R" => window (topLine k)

def lastCycles : (K).cycles 2 ≅ (K).X 2 :=
  (K).iCyclesIso 2 3 (ComplexShape.next_eq' _ rfl) (by
    exact CochainComplex.of_d _ _ _ (2 : ℤ))

def classOf : ModuleCat.of k (Intersection k) ⟶ (K).homology 2 :=
  (lastCycles k).inv ≫ (K).homologyπ 2

theorem read_class : classOf k ≫ ((reduced k).toHomologyIso 2).hom ≫ (readLine k 2).hom =
    ModuleCat.ofHom (residue k) := by
  change ((lastCycles k).inv ≫ (K).homologyπ 2) ≫
    homologyMap (chain (traceMap k)) 2 ≫ (readLine k 2).hom = _
  rw [Category.assoc, homologyπ_naturality_assoc]
  simp only [readLine, Iso.trans_hom, Iso.symm_hom, isoHomologyπ_hom_inv_id_assoc,
    iCyclesIso_hom, cyclesMap_i, lastCycles, iCyclesIso_inv_hom_id_assoc]
  rfl

def shiftedClass : ModuleCat.of k (Intersection k) ⟶ (coefficients k (-1)).homology 0 :=
  classOf k ≫ (move k (-1) 0 2 (by decide)).inv

theorem read_shifted : shiftedClass k ≫ (shifted k).hom = ModuleCat.ofHom (residue k) := by
  simp only [shiftedClass, shifted, testIso, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact read_class k

theorem witness : (shifted k).hom (shiftedClass k (dlog k)) = (1 : k) := by
  change (shiftedClass k ≫ (shifted k).hom) (dlog k) = _
  rw [read_shifted]
  exact residue_dlog k

theorem witness_ne : shiftedClass k (dlog k) ≠ 0 := by
  intro e
  have h := witness k
  rw [e, map_zero] at h
  exact zero_ne_one h

end
end GLC1.ProjectiveLine.Rigid
