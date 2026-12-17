import GLCProjectiveZeroGroups

/-! Classes of actual signed cocycles in the pointwise derived object. Evaluation reads the zero-chart constant term and dX/X has residue one. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.RegularDR
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open TwoChart Cartier Cartier.Augmentation DerivedCategory
attribute [local instance] HasDerivedCategory.standard
variable (k : Type u) [Field k]
local notation "S" => ShortComplex.map (DeRham.total k) (forgetK k)
local notation "M" => ShortComplex.map (Rigid.modes k) (forgetK k)
local notation "A" => window S
local notation "B" => window M
local notation "E" => globalSections k
open HomologicalComplex
local notation "V" => AddCommGrp.of k

def fromCycles (i : ℤ) : (A).cycles i ⟶ group k i :=
  (A).homologyπ i ≫ (compareGroup k i).inv

theorem read_cycle (i : ℤ) :
    fromCycles k i ≫ (readGroup k i).hom =
    (A).iCycles i ≫ (contract k).hom.f i := by
  simp only [fromCycles, readGroup, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  change (A).homologyπ i ≫ homologyMap (contract k).hom i ≫ (readModes k i).hom = _
  rw [homologyπ_naturality_assoc]
  simp only [readModes, Iso.trans_hom, Iso.symm_hom, isoHomologyπ_hom_inv_id_assoc,
    iCyclesIso_hom, cyclesMap_i]

theorem evaluation_cycle (x : (A).cycles 0) :
    (evaluation k).hom (fromCycles k 0 x) = Rigid.atZero k ((A).iCycles 0 x) :=
  CategoryTheory.congr_fun (read_cycle k 0) x

def terminalCycles : (A).cycles 2 ≅ (A).X 2 :=
  (A).iCyclesIso 2 3 (ComplexShape.next_eq' _ rfl) (by
    exact CochainComplex.of_d _ _ _ (2 : ℤ))

def classOf : (A).X 2 ⟶ group k 2 :=
  (terminalCycles k).inv ≫ fromCycles k 2

theorem read_class : classOf k ≫ (residue k).hom = (contract k).hom.f 2 := by
  rw [classOf, residue, Category.assoc, read_cycle, terminalCycles, iCyclesIso_inv_hom_id_assoc]

theorem residue_class (x : Cech.Intersection k) :
    (residue k).hom (classOf k x) = DeRham.residue k x :=
  CategoryTheory.congr_fun (read_class k) x

def logarithm : group k 2 := classOf k (DeRham.dlog k)

theorem residue_logarithm : (residue k).hom (logarithm k) = (1 : k) :=
  (residue_class k _).trans (DeRham.residue_dlog k)

theorem logarithm_ne : logarithm k ≠ 0 := by
  intro h
  have e := residue_logarithm k
  rw [h, map_zero] at e
  exact zero_ne_one e

end
end GLC1.ProjectiveLine.RegularDR
