import GLCJetUnframeMatrix

/-! A commuting square transports the matrix. The framed isomorphism
is between actual endpoint tensors over the chart algebra. -/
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

variable {W V : Type} [CommRing W] [CommRing V] [Algebra W V]
  {p' q' : R →+* W} {a' b' : A →+* V}
  (f : J →+* W)
  (hp : ∀ r, f (p r) = p' r) (hq : ∀ r, f (q r) = q' r)
  (g : U →+* V) (hs : ∀ z, g (algebraMap J U z) = algebraMap W V (f z))
  (ha' : ∀ r, algebraMap W V (p' r) = a' (algebraMap R A r))
  (hb' : ∀ r, algebraMap W V (q' r) = b' (algebraMap R A r))
  (sa : ∀ x, g (a x) = a' x) (sb : ∀ x, g (b x) = b' x)

include hs sa sb in
theorem record_extend :
    record ha' hb' e (extend f hp hq E) = g.mapMatrix (record ha hb e E) :=
  unique_record _ _ _ _ _ (read_extend f hp hq g hs e ha hb ha' hb' sa sb E _
    (evaluate ha hb e E))

def restrictIso : Pull a (m → A) ≃ₗ[U] Pull b (m → A) :=
  (Curl.column a m).trans ((inFrame ha hb e E).trans (Curl.column b m).symm)

def changeColumn (z : Pull p M) : Pull a (m → A) :=
  (Curl.column a m).symm (Glue.read p a ha e z)

theorem change_gen (x : M) :
    changeColumn ha e (gen p x) = gen a (e (1 ⊗ₜ[R] x)) := by
  apply (Curl.column a m).injective
  rw [changeColumn,LinearEquiv.apply_symm_apply,read_gen]
  exact funext fun i => (Curl.column_gen a _ i).symm

theorem restrict_apply (x : Pull a (m → A)) :
    Curl.column b m (restrictIso ha hb e E x) =
      (record ha hb e E).mulVecLin (Curl.column a m x) := by
  rw [action,restrictIso,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]

theorem change_square (z : Pull p M) :
    restrictIso ha hb e E (changeColumn ha e z) = changeColumn hb e (E z) := by
  apply (Curl.column b m).injective
  rw [restrict_apply,changeColumn,changeColumn,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply,evaluate ha hb e E]

theorem record_entry (i j : m) :
    Curl.column b m (restrictIso ha hb e E (gen a (Pi.single j 1))) i =
      record ha hb e E i j := by
  have c : Curl.column a m (gen a (Pi.single j 1)) = Pi.single j 1 := by
    funext s
    rw [Curl.column_gen]
    by_cases h : s = j <;> simp [Pi.single_apply,h]
  rw [restrict_apply,c,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  rfl

end
end GLCJet.Unframe
