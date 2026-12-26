import GLCJetTowerData

/-! The diagonal fixes degree zero. In positive orders the formally
étale first-jet uniqueness theorem applies to both restricted matrices. -/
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
open EtalePolynomialFaces
variable {B : Type} [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  {m : Type} [Fintype m] [DecidableEq m] (e : B ⊗[R] M ≃ₗ[B] (m → B))
  (E H : System k R M)

theorem aug_injective (k B : Type) [CommRing k] [CommRing B] [Algebra k B] :
    Function.Injective (aug k B 0) := by
  intro x y h
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  apply Ideal.Quotient.eq.mpr
  rw [pow_one]
  change Algebra.TensorProduct.lmul' (S := B) k (x - y) = 0
  rw [map_sub,sub_eq_zero]
  exact h

theorem at_zero : mat e (E.iso 0) = 1 := by
  have h := (mat_norm e (E.iso 0) (E.normal 0)).trans
    (map_one (aug k B 0).toRingHom.mapMatrix).symm
  exact Matrix.ext fun i j => aug_injective k B (congrArg (fun T => T i j) h)

theorem cut_mat {n d : ℕ} (h : n ≤ d) :
    (GraphShear.cut k B h).mapMatrix (mat e (E.iso d)) = mat e (E.iso n) := by
  rw [mat_cut,E.cut]

theorem chart_ext [Algebra ℚ B] (c : Chart k B)
    (h : E.iso 1 = H.iso 1) (d : ℕ) : mat e (E.iso d) = mat e (H.iso d) := by
  cases d with
  | zero => rw [at_zero,at_zero]
  | succ d =>
    letI := c.alg
    letI := c.tower
    letI := c.etale
    have hd : 1 ≤ d+1 := Nat.succ_le_succ (Nat.zero_le d)
    exact actual_etale_cocycle_first_jet_unique k (Fin 2) B _ hd _ _
      (mat_cocycle e _ (E.law _)) (mat_cocycle e _ (H.law _))
      ((cut_mat e E (Nat.zero_le _)).trans (at_zero e E))
      ((cut_mat e H (Nat.zero_le _)).trans (at_zero e H))
      ((cut_mat e E hd).trans ((congrArg (mat e) h).trans (cut_mat e H hd).symm))

end
end GLCJet.Tower
