import GLCJetCurlCover

/-! Read an arbitrary endpoint isomorphism after extension of scalars
through a given frame. Images of original sections suffice to identify
the resulting matrix. -/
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

variable {R J A U M : Type} [CommRing R] [CommRing J] [CommRing A] [CommRing U]
  [AddCommGroup M] [Module R M] [Algebra R A] [Algebra J U]
  {m : Type} [Fintype m] [DecidableEq m]
  {p q : R →+* J} {a b : A →+* U}
  (ha : ∀ r, algebraMap J U (p r) = a (algebraMap R A r))
  (hb : ∀ r, algebraMap J U (q r) = b (algebraMap R A r))
  (e : A ⊗[R] M ≃ₗ[A] (m → A)) (E : Pull p M ≃ₗ[J] Pull q M)

def inFrame : (m → U) ≃ₗ[U] (m → U) :=
  (baseFrame p a ha e).symm.trans
    ((LinearEquiv.baseChange J U _ _ E).trans (baseFrame q b hb e))

def record : Matrix m m U := LinearMap.toMatrix' (inFrame ha hb e E).toLinearMap

theorem action (v : m → U) :
    (record ha hb e E).mulVecLin v = inFrame ha hb e E v := by
  rw [record,← Matrix.toLin'_apply',Matrix.toLin'_toMatrix']
  rfl

theorem evaluate (z : Pull p M) :
    Glue.read q b hb e (E z) = (record ha hb e E).mulVecLin (Glue.read p a ha e z) := by
  rw [action]
  change baseFrame q b hb e ((1:U) ⊗ₜ[J] E z) =
    inFrame ha hb e E (baseFrame p a ha e ((1:U) ⊗ₜ[J] z))
  simp only [inFrame,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.baseChange,AlgebraTensorModule.congr_tmul,LinearEquiv.refl_apply]

theorem unique_record (T : Matrix m m U)
    (h : ∀ z, Glue.read q b hb e (E z) = T.mulVecLin (Glue.read p a ha e z)) :
    record ha hb e E = T := by
  letI := a.toAlgebra
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_apply',Matrix.toLin'_apply']
  apply LinearMap.ext
  apply Overlap.on_coords R A U e
  · rw [map_zero,map_zero]
  · intro x y hx hy
    rw [map_add,map_add,hx,hy]
  · intro c x hx
    rw [map_smul,map_smul,hx]
  · intro x
    have t := (evaluate ha hb e E (gen p x)).symm.trans (h (gen p x))
    rw [read_gen] at t
    exact t

theorem record_trans {r : R →+* J} {c : A →+* U}
    (hc : ∀ x, algebraMap J U (r x) = c (algebraMap R A x))
    (D : Pull q M ≃ₗ[J] Pull r M) :
    record ha hc e (E.trans D) = record hb hc e D * record ha hb e E := by
  apply unique_record
  intro z
  rw [LinearEquiv.trans_apply,evaluate hb hc e D,evaluate ha hb e E]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec]

theorem record_refl :
    record ha ha e (LinearEquiv.refl J (Pull p M)) = 1 := by
  apply unique_record
  intro z
  rw [LinearEquiv.refl_apply,Matrix.mulVecLin_apply,Matrix.one_mulVec]

end
end GLCJet.Unframe
