import GLCJetTenBundle

/-! Read a tensor entry by a balanced product of two endpoint coordinates. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Tower.Ten
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 230000
open LocalChart Glue Law Unframe
attribute [local instance] Glue.pullModule

variable {R J U : Type} [CommRing R] [CommRing J] [CommRing U] [Algebra J U]
  {m : Type} [Fintype m] [DecidableEq m]
  {p q : R →+* J} {a b : R →+* U}
  (ha : ∀ r, algebraMap J U (p r) = a (algebraMap R R r))
  (hb : ∀ r, algebraMap J U (q r) = b (algebraMap R R r))
local notation "V" => (m → R)

def rowAt (i : m) : Pull q V →ₗ[J] U :=
  (LinearMap.proj i).comp (Glue.read q b hb (TensorProduct.lid R V))

theorem row_gen (E : Pull p V ≃ₗ[J] Pull q V) (i j : m) :
    rowAt hb i (E (gen p (Pi.single j 1))) =
      record ha hb (TensorProduct.lid R V) E i j := by
  change Glue.read q b hb (TensorProduct.lid R V) (E _) i = _
  rw [evaluate ha hb,read_gen,Matrix.mulVecLin_apply]
  have h : (fun t => a ((TensorProduct.lid R V)
      ((1:R) ⊗ₜ[R] (Pi.single j (1:R) : V)) t)) = Pi.single j 1 := by
    ext t
    by_cases ht : t = j
    · subst t; simp
    · simp [ht]
  rw [h,Matrix.mulVec_single_one]
  rfl

def readPair (i l : m) : Pull q (V ⊗[R] V) →ₗ[J] U :=
  (TensorProduct.lift (LinearMap.mul J U)).comp
    ((TensorProduct.map (rowAt hb i) (rowAt hb l)).comp (dist q V V).toLinearMap)

theorem read_product (E H : Pull p V ≃ₗ[J] Pull q V) (i l j r : m) :
    readPair hb i l (product p q E H (gen p ((Pi.single j 1 : V) ⊗ₜ[R] (Pi.single r 1 : V)))) =
      record ha hb (TensorProduct.lid R V) E i j *
      record ha hb (TensorProduct.lid R V) H l r := by
  rw [product_gen,readPair,LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    join,LinearEquiv.apply_symm_apply,TensorProduct.map_tmul,TensorProduct.lift.tmul,
    row_gen ha hb,row_gen ha hb]
  rfl

end
end GLCJet.Tower.Ten
