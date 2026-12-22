import GLCFaithfullyFlatComplex
import GLCAmitsurAugmentation

/-! Draft: the actual flat scalar-extension comparison on cohomology,
with its reading on the adjoint unit. -/
open CategoryTheory CategoryTheory.Limits TensorProduct GLCAmitsurAugmentation
open scoped TensorProduct ChangeOfRings
namespace GLCFlatCofaceHomology
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
local notation "F" => GLCFaithfullyFlatComplex.standardExtension A B
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCFaithfullyFlatComplex.standard_additive
attribute [local instance] GLCFaithfullyFlatComplex.standard_homology
variable (C : CochainComplex (ModuleCat.{u} A) ℕ)
abbrev extended := ((F).mapHomologicalComplex up).obj C
local notation "C₁" => extended A B C

def homologyCompare (q : ℕ) : (C₁).homology q ≅ (F).obj (C.homology q) :=
  (C.sc q).mapHomologyIso (F)

def cyclesCompare (q : ℕ) : (C₁).cycles q ≅ (F).obj (C.cycles q) :=
  (C.sc q).mapCyclesIso (F)

theorem cycles_compare_i (q : ℕ) :
    (cyclesCompare A B C q).inv ≫ (C₁).iCycles q = (F).map (C.iCycles q) := by
  rw [← cancel_epi (cyclesCompare A B C q).hom, Iso.hom_inv_id_assoc]
  exact ((C.sc q).mapCyclesIso_hom_iCycles (F)).symm

theorem cycles_compare_π (q : ℕ) :
    (cyclesCompare A B C q).inv ≫ (C₁).homologyπ q =
      (F).map (C.homologyπ q) ≫ (homologyCompare A B C q).inv := by
  let h := (C.sc q).homologyData.left
  let hF := h.map (F)
  change ((C.sc q).mapCyclesIso (F)).inv ≫ ((C.sc q).map (F)).homologyπ =
    (F).map (C.sc q).homologyπ ≫ ((C.sc q).mapHomologyIso (F)).inv
  rw [h.mapCyclesIso_eq (F), h.mapHomologyIso_eq (F)]
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Category.assoc]
  rw [← hF.π_comp_homologyIso_inv]
  change (F).map h.cyclesIso.hom ≫ (F).map h.π ≫ hF.homologyIso.inv =
    (F).map (C.sc q).homologyπ ≫ (F).map h.homologyIso.hom ≫ hF.homologyIso.inv
  simp only [← (F).map_comp_assoc, h.homologyπ_comp_homologyIso_hom]

omit [Module.Flat A B] in
theorem cycle_after_extension (q : ℕ) (x : C.X q) (hx : C.d q (q+1) x = 0) :
    (C₁).d q (q+1) ((1 : B) ⊗ₜ[A,algebraMap A B] x) = 0 := by
  change ((1 : B) ⊗ₜ[A,algebraMap A B] (C.d q (q+1) x)) = 0
  rw [hx, TensorProduct.tmul_zero]

theorem cycleRep_compare (q : ℕ) (x : C.X q) (hx : C.d q (q+1) x = 0) :
    (cyclesCompare A B C q).inv ((1 : B) ⊗ₜ[A,algebraMap A B] cycleRep C q x hx) =
      cycleRep (C₁) q ((1 : B) ⊗ₜ[A,algebraMap A B] x) (cycle_after_extension A B C q x hx) := by
  apply (ModuleCat.mono_iff_injective ((C₁).iCycles q)).mp inferInstance
  rw [apply_comp_eq (cycles_compare_i A B C q), iCycles_cycleRep]
  change ((1 : B) ⊗ₜ[A,algebraMap A B] (C.iCycles q (cycleRep C q x hx))) = _
  rw [iCycles_cycleRep]

/-- The canonical comparison reads on classes as extension of the
representative, not merely an abstract isomorphism of modules. -/
theorem cycleClass_compare (q : ℕ) (x : C.X q) (hx : C.d q (q+1) x = 0) :
    (homologyCompare A B C q).inv ((1 : B) ⊗ₜ[A,algebraMap A B] cycleClass C q x hx) =
      cycleClass (C₁) q ((1 : B) ⊗ₜ[A,algebraMap A B] x) (cycle_after_extension A B C q x hx) := by
  unfold cycleClass
  have h := apply_comp_eq_comp (cycles_compare_π A B C q)
    ((1 : B) ⊗ₜ[A,algebraMap A B] cycleRep C q x hx)
  rw [cycleRep_compare] at h
  exact h.symm

variable {D : CochainComplex (ModuleCat.{u} B) ℕ}

/-- The cohomology map of a flat adjoint coface is literally base change
followed by its induced homology map. -/
def adjointHomology (g : (C₁) ⟶ D) (q : ℕ) :
    (F).obj (C.homology q) ⟶ D.homology q :=
  (homologyCompare A B C q).inv ≫ HomologicalComplex.homologyMap g q

theorem adjointHomology_isIso (g : (C₁) ⟶ D) [QuasiIso g] (q : ℕ) :
    IsIso (adjointHomology A B C g q) := by
  unfold adjointHomology
  infer_instance

theorem adjointHomology_unit_read (g : (C₁) ⟶ D) (q : ℕ)
    (x : C.X q) (hx : C.d q (q+1) x = 0) :
    ∃ hy : D.d q (q+1) (g.f q ((1 : B) ⊗ₜ[A,algebraMap A B] x)) = 0,
      (ModuleCat.extendRestrictScalarsAdj (algebraMap A B)).homEquiv _ _
          (adjointHomology A B C g q) (cycleClass C q x hx) =
        cycleClass D q (g.f q ((1 : B) ⊗ₜ[A,algebraMap A B] x)) hy := by
  rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  unfold adjointHomology
  rw [ModuleCat.comp_apply, cycleClass_compare]
  exact cycleClass_map (C₁) D g q _ (cycle_after_extension A B C q x hx)

local notation "R" => ModuleCat.restrictScalars (algebraMap A B)

/-- The actual semilinear chain map adjoint to a scalar-extended coface. -/
def chainAdjoint (g : (C₁) ⟶ D) : C ⟶ ((R).mapHomologicalComplex up).obj D where
  f q := (ModuleCat.extendRestrictScalarsAdj (algebraMap A B)).homEquiv _ _ (g.f q)
  comm' p q h := by
    apply ModuleCat.hom_ext
    ext x
    change D.d p q (g.f p ((1 : B) ⊗ₜ[A,algebraMap A B] x)) =
      g.f q ((1 : B) ⊗ₜ[A,algebraMap A B] C.d p q x)
    exact apply_comp_eq_comp (g.comm' p q h) ((1 : B) ⊗ₜ[A,algebraMap A B] x)

omit [Module.Flat A B] in
theorem chainAdjoint_read (g : (C₁) ⟶ D) (q : ℕ) (x : C.X q) :
    (chainAdjoint A B C g).f q x = g.f q ((1 : B) ⊗ₜ[A,algebraMap A B] x) := rfl

omit [Module.Flat A B] in
instance restrict_homology : (R).PreservesHomology where
  preservesKernels _ := inferInstance
  preservesCokernels _ := inferInstance

abbrev restricted (D : CochainComplex (ModuleCat.{u} B) ℕ) :=
  ((R).mapHomologicalComplex up).obj D

def restrictHomologyCompare (D : CochainComplex (ModuleCat.{u} B) ℕ) (q : ℕ) :
    (restricted A B D).homology q ≅ (R).obj (D.homology q) :=
  (D.sc q).mapHomologyIso (R)

omit [Module.Flat A B] in
theorem restrict_cycles_π (D : CochainComplex (ModuleCat.{u} B) ℕ) (q : ℕ) :
    ((D.sc q).mapCyclesIso (R)).inv ≫ (restricted A B D).homologyπ q =
      (R).map (D.homologyπ q) ≫ (restrictHomologyCompare A B D q).inv := by
  let h := (D.sc q).homologyData.left
  let hR := h.map (R)
  change ((D.sc q).mapCyclesIso (R)).inv ≫ ((D.sc q).map (R)).homologyπ =
    (R).map (D.sc q).homologyπ ≫ ((D.sc q).mapHomologyIso (R)).inv
  rw [h.mapCyclesIso_eq (R), h.mapHomologyIso_eq (R)]
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Category.assoc]
  rw [← hR.π_comp_homologyIso_inv]
  change (R).map h.cyclesIso.hom ≫ (R).map h.π ≫ hR.homologyIso.inv =
    (R).map (D.sc q).homologyπ ≫ (R).map h.homologyIso.hom ≫ hR.homologyIso.inv
  simp only [← (R).map_comp_assoc, h.homologyπ_comp_homologyIso_hom]

omit [Module.Flat A B] in
theorem restrict_cycleClass (D : CochainComplex (ModuleCat.{u} B) ℕ) (q : ℕ)
    (x : D.X q) (hx : D.d q (q+1) x = 0) :
    (restrictHomologyCompare A B D q).hom
      (cycleClass (restricted A B D) q x hx) = cycleClass D q x hx := by
  let e := (D.sc q).mapCyclesIso (R)
  have h : e.inv (cycleRep D q x hx) = cycleRep (restricted A B D) q x hx := by
    apply (ModuleCat.mono_iff_injective ((restricted A B D).iCycles q)).mp inferInstance
    have hi : e.inv ≫ (restricted A B D).iCycles q = (R).map (D.iCycles q) := by
      rw [← cancel_epi e.hom, Iso.hom_inv_id_assoc]
      exact ((D.sc q).mapCyclesIso_hom_iCycles (R)).symm
    calc
      _ = (R).map (D.iCycles q) (cycleRep D q x hx) := apply_comp_eq hi (cycleRep D q x hx)
      _ = x := iCycles_cycleRep D q x hx
      _ = _ := (iCycles_cycleRep (restricted A B D) q x hx).symm
  unfold cycleClass
  have hπ := apply_comp_eq_comp (restrict_cycles_π A B D q) (cycleRep D q x hx)
  change (restricted A B D).homologyπ q (e.inv (cycleRep D q x hx)) =
    (restrictHomologyCompare A B D q).inv (D.homologyπ q (cycleRep D q x hx)) at hπ
  rw [h] at hπ
  rw [hπ]
  exact apply_comp_id (restrictHomologyCompare A B D q).inv_hom_id _

/-- The induced map on restricted cohomology is precisely adjoint to the
flat cohomology map, not just equal after a change of representatives. -/
theorem homology_chainAdjoint (g : (C₁) ⟶ D) (q : ℕ) :
    HomologicalComplex.homologyMap (chainAdjoint A B C g) q ≫
      (restrictHomologyCompare A B D q).hom =
    (ModuleCat.extendRestrictScalarsAdj (algebraMap A B)).homEquiv _ _
      (adjointHomology A B C g q) := by
  apply ModuleCat.hom_ext
  ext z
  obtain ⟨x,hx,rfl⟩ := cycleClass_lift C q z
  obtain ⟨hy,hh⟩ := cycleClass_map C (restricted A B D) (chainAdjoint A B C g) q x hx
  obtain ⟨hz,hg⟩ := adjointHomology_unit_read A B C g q x hx
  change (restrictHomologyCompare A B D q).hom
    (HomologicalComplex.homologyMap (chainAdjoint A B C g) q (cycleClass C q x hx)) = _
  rw [hh, hg]
  exact restrict_cycleClass A B D q _ hz

omit [Module.Flat A B] in
/-- Extend the actual induced semilinear cohomology map by the
extension/restriction adjunction. This is the coface used in descent. -/
def cohomologyCoface (g : (C₁) ⟶ D) (q : ℕ) :
    (F).obj (C.homology q) ⟶ D.homology q :=
  ((ModuleCat.extendRestrictScalarsAdj (algebraMap A B)).homEquiv _ _).symm
    (HomologicalComplex.homologyMap (chainAdjoint A B C g) q ≫
      (restrictHomologyCompare A B D q).hom)

theorem cohomologyCoface_eq (g : (C₁) ⟶ D) (q : ℕ) :
    cohomologyCoface A B C g q = adjointHomology A B C g q := by
  unfold cohomologyCoface
  rw [homology_chainAdjoint, Equiv.symm_apply_apply]

theorem cohomologyCoface_isIso (g : (C₁) ⟶ D) [QuasiIso g] (q : ℕ) :
    IsIso (cohomologyCoface A B C g q) := by
  rw [cohomologyCoface_eq]
  exact adjointHomology_isIso A B C g q

end
end GLCFlatCofaceHomology
