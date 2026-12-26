import GLCJetUnframeNormalize

/-! Derive ordinary transition matrices from the two frames. No
overlap choices or matching equations are part of the cover input. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Tower
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 220000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule

open Unframe
variable {k R M : Type} [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
variable {m : Type} [Fintype m] [DecidableEq m]
  {s : Set R} {A : s → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)] [∀ i, Algebra ℚ (A i)]

section
variable (B S : Type) [CommRing B] [CommRing S] [Algebra R B] [Algebra R S]
  [Algebra B S] [IsScalarTower R B S] (e : B ⊗[R] M ≃ₗ[B] (m → B))

def continued : S ⊗[R] M ≃ₗ[S] (m → S) :=
  (AlgebraTensorModule.cancelBaseChange R B S S M).symm.trans
    ((LinearEquiv.baseChange B S _ _ e).trans (piScalarRight B S S m))

theorem continued_gen (x : M) :
    continued B S e ((1:S) ⊗ₜ[R] x) = Overlap.coords R B S e x := by
  simp only [continued,LinearEquiv.trans_apply,AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearEquiv.baseChange,AlgebraTensorModule.congr_tmul,LinearEquiv.refl_apply,
    piScalarRight_apply,piScalarRightHom_tmul,Algebra.smul_def,mul_one]
  rfl
end

def asUnit {S : Type} [CommRing S] (D : (m → S) ≃ₗ[S] (m → S)) : (Matrix m m S)ˣ where
  val := LinearMap.toMatrix' D.toLinearMap
  inv := LinearMap.toMatrix' D.symm.toLinearMap
  val_inv := by rw [← LinearMap.toMatrix'_comp,← LinearMap.toMatrix'_id];exact congrArg LinearMap.toMatrix' (LinearMap.ext fun x => D.apply_symm_apply x)
  inv_val := by rw [← LinearMap.toMatrix'_comp,← LinearMap.toMatrix'_id];exact congrArg LinearMap.toMatrix' (LinearMap.ext fun x => D.symm_apply_apply x)

theorem edges {C : M →+ (Ω[R⁄k] ⊗[R] M)} (F : Overlap.Frames C m A) (i j : s) :
    Edge F i j := by
  let S := Localization.Away (algebraMap R (A i) j.val)
  letI := F.loc j
  have h : IsUnit (algebraMap R S j.val) := by
    rw [IsScalarTower.algebraMap_apply R (A i) S]
    exact IsLocalization.Away.algebraMap_isUnit _
  let f : A j →+* S := IsLocalization.Away.lift j.val h
  letI := f.toAlgebra
  letI : IsScalarTower R (A j) S :=
    IsScalarTower.of_algebraMap_eq fun r => (IsLocalization.Away.lift_eq j.val h r).symm
  letI : IsScalarTower k (A j) S := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k R S,IsScalarTower.algebraMap_apply k R (A j),
      ← IsScalarTower.algebraMap_apply R (A j) S]
  let D := (continued (A i) S (F.frame i)).symm.trans (continued (A j) S (F.frame j))
  refine Edge.mk S (asUnit D) ?_
  intro x
  change (LinearMap.toMatrix' D.toLinearMap).mulVecLin _ = _
  rw [← Matrix.toLin'_apply',Matrix.toLin'_toMatrix',← continued_gen,← continued_gen]
  exact congrArg (continued (A j) S (F.frame j))
    ((continued (A i) S (F.frame i)).symm_apply_apply _)

end
end GLCJet.Tower
