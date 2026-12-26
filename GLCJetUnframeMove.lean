import GLCJetUnframePair

/-! A nonconstant change of the basis used for reading a transport
can equivalently be made on the original module when it is free. -/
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

variable {R J U : Type} [CommRing R] [CommRing J] [CommRing U] [Algebra J U]
  {m : Type} [Fintype m] [DecidableEq m]
  {p : R →+* J} {a : R →+* U} (ha : ∀ r, algebraMap J U (p r) = a (algebraMap R R r))
  (G : (m → R) ≃ₗ[R] (m → R))

theorem moved_read (z : Pull p (m → R)) :
    Glue.read p a ha ((TensorProduct.lid R _).trans G) z =
    Glue.read p a ha (TensorProduct.lid R _) (Reverse.liftMap p G.toLinearMap z) := by
  induction z using Reverse.pull_induct p with
  | hz => simp
  | ha x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | hg r x =>
    rw [map_smul,map_smul,map_smul,Reverse.lift_gen,read_gen,read_gen]
    simp only [LinearEquiv.trans_apply,TensorProduct.lid_tmul,one_smul,LinearEquiv.coe_coe]

variable {k : Type} [CommRing k] [Algebra k R] {d : ℕ}
  (E H : JetIso k R (m → R) d)
local notation "PR" => AlgHom.toRingHom (right k R d)
local notation "LR" => AlgHom.toRingHom (left k R d)

theorem moved_mat (h : ∀ z, Reverse.liftMap LR G.toLinearMap (E z) =
    H (Reverse.liftMap PR G.toLinearMap z)) :
    mat ((TensorProduct.lid R _).trans G) E = mat (TensorProduct.lid R _) H := by
  letI := (Overlap.pair k R R d).toAlgebra
  unfold mat
  apply unique_record
  intro z
  rw [moved_read,moved_read,h,evaluate (p := PR) (q := LR) (a := PR) (b := LR)
    (Overlap.right k R R d) (Overlap.left k R R d) (TensorProduct.lid R _) H]

variable [Algebra ℚ R]
theorem single_mat (C : (m → R) →+ (Ω[R⁄k] ⊗[R] (m → R)))
    (c : Chart k R) (hc : Leibniz k R (m → R) C) (fc : GLCCurveFlat.Flat C hc) (n : ℕ) :
    mat (TensorProduct.lid R _) (transport (single k R C c hc) hc fc (self_edges k R C c hc) n) =
      via k R C c n := by
  letI := (Overlap.pair k R R n).toAlgebra
  unfold mat
  apply unique_record
  exact restriction (single k R C c hc) hc fc (self_edges k R C c hc) n ⟨1,rfl⟩

end
end GLCJet.Unframe
