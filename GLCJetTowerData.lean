import GLCJetTowerFirst

/-! The objects being compared have no local data fields. The auxiliary
cover only specifies rings, two-coordinate charts and module frames. -/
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

structure FlatOp (k R M : Type) [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] where
  op : M →+ (Ω[R⁄k] ⊗[R] M)
  rule : Leibniz k R M op
  flat : GLCCurveFlat.Flat op rule

structure System (k R M : Type) [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] where
  iso : ∀ d, JetIso k R M d
  normal : ∀ d, Normalized (iso d)
  cut : ∀ {n d} (h : n ≤ d), reduceJet (iso d) h = iso n
  law : ∀ d, Cocycle (iso d)

structure Cover (k R M m : Type) [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] (s : Set R) (A : s → Type)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] [∀ i, Algebra R (A i)]
    [∀ i, IsScalarTower k R (A i)] where
  finite : Finite s
  spans : Ideal.span s = ⊤
  loc : ∀ i, IsLocalization.Away i.val (A i)
  chart : ∀ i, Chart k (A i)
  frame : ∀ i, A i ⊗[R] M ≃ₗ[A i] (m → A i)

theorem flat_ext {C D : FlatOp k R M} (h : C.op = D.op) : C = D := by
  cases C
  cases D
  cases h
  rfl

theorem system_ext {E H : System k R M} (h : ∀ d, E.iso d = H.iso d) : E = H := by
  have t : E.iso = H.iso := funext h
  cases E
  cases H
  cases t
  rfl

def extract (F : Cover k R M m s A) (E : System k R M) : FlatOp k R M where
  op := Reverse.recover k R (E.iso 1)
  rule := Reverse.leibniz k R (E.iso 1) (E.normal 1)
  flat := converse F.finite F.spans F.loc F.chart F.frame (E.iso 1) (E.iso 2)
    (E.normal 1) (E.cut (show 1 ≤ 2 by decide)) (E.law 2)

end
end GLCJet.Tower
