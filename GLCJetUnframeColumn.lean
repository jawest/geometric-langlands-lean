import GLCJetUnframeScalar

/-! Base extension of an isomorphism between free endpoint modules
acts by the entrywise image of its matrix. -/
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

variable {R B W : Type} [CommRing R] [CommRing B] [CommRing W]
  {m : Type} [Fintype m] [DecidableEq m]
  {p q : R →+* B} {p' q' : R →+* W}
  (f : B →+* W) (hp : ∀ r, f (p r) = p' r) (hq : ∀ r, f (q r) = q' r)

theorem column_send (z : Pull p (m → R)) :
    Curl.column p' m (send f hp z) = f ∘ Curl.column p m z := by
  letI := f.toAlgebra
  induction z using Reverse.pull_induct p with
  | hz => simp [send,Function.comp_def];rfl
  | ha x y hx hy =>
    have add : send f hp (x+y) = send f hp x + send f hp y := by
      simp only [send,tmul_add,map_add]
    rw [add,map_add,hx,hy,map_add]
    exact funext fun _ => (map_add f _ _).symm
  | hg c x =>
    rw [Reverse.send_scalar,send_gen,map_smul,map_smul]
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply,Curl.column_gen,map_mul,hp]

theorem column_extend (D : Pull p (m → R) ≃ₗ[B] Pull q (m → R))
    (T : Matrix m m B) (h : ∀ z, Curl.column q m (D z) = T.mulVecLin (Curl.column p m z))
    (y : Pull p' (m → R)) :
    Curl.column q' m (extend f hp hq D y) = (f.mapMatrix T).mulVecLin (Curl.column p' m y) := by
  induction y using generate p' with
  | hz => simp
  | ha x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | hs c x hx => rw [map_smul,map_smul,hx,map_smul,map_smul]
  | hg x =>
    rw [← send_gen f hp,extend_send,column_send f hq,h,column_send f hp]
    exact Glue.mv f T _

end
end GLCJet.Unframe
