import GLCProjectiveDeformShift

/-! Lift actual cocycles through a shifted comparison and compute their cohomology classes. -/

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
variable {K A : CochainComplex AddCommGrp.{u} ℤ} {n : ℤ}
    (e : K ≅ A⟦n⟧) (i j : ℤ) (h : n + i = j)

def unshiftCycle : A.cycles j ⟶ (A⟦n⟧).cycles i :=
  ShortComplex.cyclesMap
    ((CochainComplex.shiftShortComplexFunctorIso AddCommGrp.{u} n i j h).inv.app A)

theorem unshiftCycle_i :
    unshiftCycle (A := A) i j h ≫ (A⟦n⟧).iCycles i =
      A.iCycles j ≫ (A.shiftFunctorObjXIso n i j (by omega)).inv :=
  ShortComplex.cyclesMap_i _

theorem unshiftCycle_class :
    unshiftCycle (A := A) i j h ≫ (A⟦n⟧).homologyπ i =
      A.homologyπ j ≫ (CochainComplex.ShiftSequence.shiftIso AddCommGrp.{u} n i j h).inv.app A := by
  rw [CochainComplex.ShiftSequence.shiftIso_inv_app]
  exact (ShortComplex.homologyπ_naturality _).symm

def representative : A.cycles j ⟶ K.cycles i :=
  unshiftCycle i j h ≫ cyclesMap e.inv i

theorem representative_i :
    representative e i j h ≫ K.iCycles i ≫ e.hom.f i =
      A.iCycles j ≫ (A.shiftFunctorObjXIso n i j (by omega)).inv := by
  rw [representative, Category.assoc, cyclesMap_i_assoc,
    ← HomologicalComplex.comp_f, e.inv_hom_id, HomologicalComplex.id_f,
    Category.comp_id, unshiftCycle_i]

theorem representative_class :
    representative e i j h ≫ K.homologyπ i =
      A.homologyπ j ≫ (shiftedGroup e i j h).inv := by
  rw [representative, Category.assoc, ← homologyπ_naturality,
    ← Category.assoc, unshiftCycle_class, Category.assoc]
  rfl

end
end GLC1.ProjectiveLine.Linearized
