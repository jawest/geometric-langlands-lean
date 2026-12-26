import GLCJetUnframeLaws

/-! Kähler extraction commutes with restriction in a varying frame.
This calculation only uses the first-order isomorphism. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Unframe
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 910000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 220000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule

open Overlap (pair)
variable {k R A M : Type} [CommRing k] [CommRing R] [CommRing A] [Algebra k R]
  [Algebra k A] [Algebra R A] [IsScalarTower k R A] [AddCommGroup M] [Module R M]
  {m : Type} [Fintype m] [DecidableEq m]
  (e : A ⊗[R] M ≃ₗ[A] (m → A))

open Overlap (triple)

local notation "PR" => AlgHom.toRingHom (right k R 1)
local notation "LR" => AlgHom.toRingHom (left k R 1)
local notation "PA" => AlgHom.toRingHom (right k A 1)
local notation "LA" => AlgHom.toRingHom (left k A 1)
local notation "W" => (m → A)
open Reverse (peel coeff recover)

theorem coeff_pair (k R A : Type) [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra k A] [Algebra R A] [IsScalarTower k R A] (z : Jets k R 1) :
    coeff k A (pair k R A 1 z) = KaehlerDifferential.map k k R A (coeff k R z) := by
  apply Reverse.inc_inj k A
  rw [Reverse.inc_coeff,← Overlap.inc,Reverse.inc_coeff,map_sub]
  have h : aug k A 1 (pair k R A 1 z) = algebraMap R A (aug k R 1 z) :=
    RingHom.congr_fun (aug_square k R A 1) z
  rw [h]
  exact congrArg (fun x => pair k R A 1 z - x) (Overlap.left k R A 1 (aug k R 1 z)).symm

def leftColumn (z : Pull LR M) : Pull LA W :=
  letI := (pair k R A 1).toAlgebra
  changeColumn (p := LR) (a := LA) (Overlap.left k R A 1) e z

theorem left_pure (r : Jets k R 1) (x : M) :
    leftColumn e (r • gen LR x) =
      pair k R A 1 r • gen LA (e (1 ⊗ₜ[R] x)) := by
  letI := (pair k R A 1).toAlgebra
  have g : leftColumn e (gen LR x) = gen LA (e (1 ⊗ₜ[R] x)) :=
    change_gen (p := LR) (a := LA) (Overlap.left k R A 1) e x
  rw [← g]
  apply (Curl.column LA m).injective
  rw [map_smul]
  simp only [leftColumn,changeColumn,LinearEquiv.apply_symm_apply,map_smul]
  exact (IsScalarTower.algebraMap_smul (Jets k A 1) r _).symm

theorem peel_left (z : Pull LR M) :
    peel k A W (leftColumn e z) = Overlap.oneForm k R A e (peel k R M z) := by
  induction z using Reverse.pull_induct LR with
  | hz => simp [leftColumn,changeColumn,Overlap.oneForm]
  | ha x y hx hy =>
    simp only [leftColumn,changeColumn,Overlap.oneForm,map_add] at hx hy ⊢
    rw [hx,hy]
  | hg r x =>
    rw [left_pure,Reverse.peel_pure,Reverse.peel_pure,Overlap.one_pure,coeff_pair]

theorem on_section (E : JetIso k R M 1) (x : M) :
    localIso e E (gen PA (e (1 ⊗ₜ[R] x))) = leftColumn e (E (gen PR x)) := by
  letI := (pair k R A 1).toAlgebra
  have z := change_square (p := PR) (q := LR) (a := PA) (b := LA)
    (Overlap.right k R A 1) (Overlap.left k R A 1) e E (gen PR x)
  rw [change_gen] at z
  exact z

theorem recover_restricts (E : JetIso k R M 1) :
    Restricts (recover k R E) e (recover k A (localIso e E)) := by
  intro x
  have h : recover k A (localIso e E) (e (1 ⊗ₜ[R] x)) =
      Overlap.oneForm k R A e (recover k R E x) := by
    change peel k A W (localIso e E (gen PA (e (1 ⊗ₜ[R] x)))) = _
    rw [on_section,peel_left]
    rfl
  rw [h,Overlap.oneForm,LinearEquiv.apply_symm_apply]

end
end GLCJet.Unframe
