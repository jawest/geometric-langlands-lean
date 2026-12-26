import GLCAmitsurUnsplitTest
import GLCAmitsurWindowCompare

/-! The cutoff is sharp at degree −1. Discarding degree zero of an integral identity disk loses the incoming disk arrow in the outgoing Hom differential. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open GLCAmitsurRoof GLCFoundations GLCAmitsurDG GLCAmitsurWord
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurWindow
variable {A : Type u} [CommRing A]
variable (X Y : ZCh A)

open GLCAmitsurRoofTest (line line_projective target)
open GLCAmitsurEfface (cover integral_flat no_functional)

/-- With the middle component injective and the preceding component
surjective, a quasi-isomorphism at the middle must reflect cycles. -/
theorem reflects (f : X ⟶ Y) [Epi (f.f (-2))] [Mono (f.f (-1))]
    (h : QuasiIsoAt f (-1)) (x : X.X (-1)) (hx : Y.d (-1) 0 (f.f (-1) x) = 0) :
    X.d (-1) 0 x = 0 := by
  let S := ShortComplex.mk _ _ (Y.iCycles_d (-1) 0)
  have ex : S.Exact := S.exact_of_f_is_kernel
    (Y.cyclesIsKernel _ _ (ComplexShape.next_eq' _ (by rfl)))
  obtain ⟨c,hc⟩ := S.moduleCat_exact_iff.mp ex _ hx
  change Y.iCycles (-1) c = f.f (-1) x at hc
  haveI := (quasiIsoAt_iff_isIso_homologyMap f (-1)).mp h
  obtain ⟨u,hu⟩ := (ModuleCat.epi_iff_surjective (X.homologyπ (-1) ≫
    homologyMap f (-1))).mp inferInstance (Y.homologyπ (-1) c)
  rw [homologyπ_naturality,ModuleCat.comp_apply] at hu
  obtain ⟨v,hv⟩ := (GLCAmitsurEfface.detect_boundary Y (-2) (c - cyclesMap f (-1) u)).mp
    (by change Y.homologyπ (-1) (c - cyclesMap f (-1) u) = 0; rw [map_sub,hu,sub_self])
  obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective (f.f (-2))).mp inferInstance v
  change Y.d (-2) (-1) (f.f (-2) w) = Y.iCycles (-1) (c - cyclesMap f (-1) u) at hv
  rw [map_sub,hc,← ModuleCat.comp_apply, f.comm, ModuleCat.comp_apply,
      ← ModuleCat.comp_apply (cyclesMap _ _) _,cyclesMap_i,ModuleCat.comp_apply,← map_sub] at hv
  have e := (ModuleCat.mono_iff_injective (f.f (-1))).mp inferInstance hv
  rw [← sub_add_cancel x (X.iCycles (-1) u),← e,map_add,← ModuleCat.comp_apply,
    d_comp_d,← ModuleCat.comp_apply,iCycles_d]
  exact zero_add _

abbrev disk := P (𝟙 line)

theorem above : disk.IsStrictlyLE 1 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i h
  exact isZero_double_X (𝟙 line) r01 i (by omega) (by omega)

theorem below : target.IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i h
  exact isZero_single_obj_X _ _ _ _ (by omega)

attribute [local instance] above below

theorem projDisk (i : ℤ) : Projective (disk.X i) := by
  by_cases h : i = 0
  · subst i; exact Projective.of_iso (e₀ (𝟙 line)).symm line_projective
  by_cases t : i = 1
  · subst i; exact Projective.of_iso (e₁ (𝟙 line)).symm line_projective
  exact (isZero_double_X (𝟙 line) r01 i h t).projective

def probe : Cochain disk target (-1) :=
  Cochain.mk fun i j _ =>
    if hi : i = 1 then
      if hj : j = 0 then
        (disk.XIsoOfEq hi).hom ≫ (e₁ (𝟙 line)).hom ≫
          (singleObjXSelf (ComplexShape.up ℤ) 0 line).inv ≫ (target.XIsoOfEq hj).inv
      else 0
    else 0

theorem live : δ (-1) 0 probe ≠ 0 := by
  intro h
  have e := congrArg (fun z : Cochain disk target 0 => z.v 0 0 rfl) h
  dsimp only at e
  rw [δ_v (-1) 0 rfl probe 0 0 rfl (-1) 1 rfl rfl,
    (target.isZero_of_isStrictlyGE 0 (-1) (by decide)).eq_of_src (target.d _ _) 0,
    comp_zero,zero_add,show disk.d 0 1 = _ from read_d (𝟙 line)] at e
  have v : probe.v 1 0 rfl =
      (e₁ (𝟙 line)).hom ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 line).inv := by
    simp [probe]
  rw [v] at e
  simp only [show (-1:ℤ)+1=0 by decide, Int.negOnePow_zero,one_smul,Category.assoc,
    Iso.inv_hom_id_assoc, Category.id_comp,Cochain.zero_v] at e
  have t := congrArg (fun z : disk.X 0 ⟶ target.X 0 =>
    (e₀ (𝟙 line)).inv ≫ z ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 line).hom) e
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,zero_comp,comp_zero] at t
  exact one_ne_zero (show (1:ℤ) = 0 from ConcreteCategory.congr_hom t (1:ℤ))

theorem too_high : ¬ QuasiIsoAt (restrictHom disk target 1) (-1) := by
  intro h
  haveI := window_iso disk target 1 0 (-2) (by decide)
  haveI := window_iso disk target 1 0 (-1) (by decide)
  apply live
  apply reflects _ _ _ h probe
  change δ (-1) 0 ((Cochain.ofHom (ι disk 1)).comp probe (zero_add (-1))) = 0
  apply Cochain.ext
  intro i j e
  by_cases h : i < 1
  · exact (off disk 1 i h).eq_of_src _ _
  · exact (isZero_single_obj_X (ComplexShape.up ℤ) 0 line j (by omega)).eq_of_tgt _ _

attribute [local instance 2000] Algebra.toModule

theorem sharp :
    (¬ ∃ ε : cover →ₗ[ℤ] ℤ, ε 1 = 1) ∧
    QuasiIsoAt (restrictWord disk target cover 0 0) (-1) ∧
    ¬ QuasiIsoAt (restrictWord disk target cover 1 0) (-1) := by
  letI := integral_flat
  refine ⟨no_functional,word_at disk target cover 0 0 0 (-1) (by decide),?_⟩
  · intro h
    haveI := upper disk 1 1
    haveI := compare_at disk target cover 0 1 0 (-1) projDisk le_rfl (by decide)
    haveI := compare_at (tail disk 1) target cover 0 1 0 (-1)
      (projective disk 1 projDisk) le_rfl (by decide)
    apply too_high
    apply (quasiIsoAt_iff_comp_right _ (compare (tail disk 1) target cover 0 0 le_rfl) (-1)).mp
    rw [← comparison_square]
    infer_instance

end GLCAmitsurWindow
