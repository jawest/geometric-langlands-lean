import GLCAmitsurChangeResolution
import GLCAmitsurLoopTest

/-! Integral test. Add the differential of a genuine degree −1 homotopy
to the identity of the multiplication-by-two resolution. The comparison
fails to be surjective in degree zero, yet fixes the Gaussian loop. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
open GLCAmitsurRoof GLCAmitsurRoofTest GLCAmitsurShift GLCAmitsurShiftTest
open GLCAmitsurLoop GLCAmitsurLoopTest GLCAmitsurChange GLCDoldKanLoop
attribute [local instance] HasDerivedCategory.standard line_projective twice_mono
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace GLCAmitsurChangeTest

def triple : P twice ⟶ P twice :=
  𝟙 _ + Homotopy.nullHomotopicMap' (C := P twice) (D := P twice)
    (oneStep twice (e₀ twice).inv)

def witness : Homotopy triple (𝟙 (P twice)) := by
  apply Homotopy.equivSubZero.invFun
  rw [triple, add_sub_cancel_left]
  exact Homotopy.nullHomotopy' _

theorem three : (e₀ twice).inv ≫ triple.f 0 ≫ (e₀ twice).hom = 𝟙 line + twice := by
  rw [triple, HomologicalComplex.add_f_apply, HomologicalComplex.id_f,
    Homotopy.nullHomotopicMap'_f (show (ComplexShape.up ℤ).Rel (-1) 0 by decide) r01]
  simp [oneStep, read_d, Preadditive.comp_add, Preadditive.add_comp]

theorem not_iso : ¬ IsIso triple := by
  intro h
  haveI : IsIso (triple.f 0) :=
    (HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.up ℤ) 0).map_isIso triple
  haveI : IsIso (𝟙 line + twice) := by rw [← three]; infer_instance
  obtain ⟨x,hx⟩ := (ModuleCat.epi_iff_surjective (𝟙 line + twice)).mp inferInstance (1 : ℤ)
  have impossible (n : ℤ) (h : n + 2 * n = 1) : False := by omega
  exact impossible x hx

theorem derived_id : Q.map triple = 𝟙 _ :=
  (HomologicalComplexUpToQuasiIso.Q_map_eq_of_homotopy witness).trans (Q.map_id _)

theorem quasi : QuasiIso triple := by
  apply (isIso_Q_map_iff_quasiIso _ _).mp
  rw [derived_id]
  infer_instance

attribute [local instance] quasi

theorem truncated_id : Q.map (CochainComplex.truncGEMap triple 1) = 𝟙 _ := by
  rw [← cancel_mono (denominatorIso twice).inv, denominator_square,
    derived_id, Category.comp_id, Category.id_comp]

theorem fixes : piEquiv triple R coeff coeff_one belowR gaussian = gaussian := by
  apply (piDerived twice R coeff coeff_one belowR).injective
  apply Multiplicative.toAdd.injective
  change (piDerived twice R coeff coeff_one belowR (piMap (pre triple R B) gaussian)).toAdd = _
  rw [pi_natural, truncated_id, Category.id_comp]

theorem moved_edge :
    turn M (mapBasedEdge M (pre triple R B) edge) = gaussian := by
  rw [← piMap_turn]
  exact fixes

theorem torsion :
    let p := turn M (mapBasedEdge M (pre triple R B) edge)
    p ≠ 1 ∧ p * p = 1 := by
  rw [moved_edge]
  exact ⟨live, square_one⟩

end GLCAmitsurChangeTest
