import GLCAffineCartierReadFlat

/-! Test one chain rule on the recovered Laurent transition.
The inverse chain rule follows from semilinearity and inversion. -/

open CategoryTheory Polynomial GLCAffineOperator
namespace GLCAffineCartier.Recovery
open Regular Geometry Punctured TwoChart
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
local notation "j" => algebraMap k[X] (AwayX k)
local notation "r" => (-(X : k[X]) ^ 2)

private theorem cancel_factor {M : Type u} [AddCommGroup M] [Module k[X] M]
    (h : Local k M) (x : M) : act h (inversion k (j r)) (r • x) = x := by
  have one : inversion k (j r) * j r = 1 := by
    rw [map_neg, map_pow, map_neg, map_pow, inversion_X, neg_mul_neg, ← mul_pow,
      mul_comm, IsLocalization.Away.mul_invSelf, one_pow]
  rw [← act_polynomial h r, ← act_mul, one, map_one]
  rfl

variable (C D : Chart (diffOpen k p))
  (e : inverted (forgetChart D) ≃ₗ[AwayX k] laurentModule (forgetChart C))

def Chain : Prop :=
  ∀ x : D.overlap.obj.carrier, e (D.overlap.obj.conn.op x) = r • C.overlap.obj.conn.op (e x)

theorem inverse_chain (h : Chain C D e) (x : C.overlap.obj.carrier) :
    e.symm (C.overlap.obj.conn.op x) = r • D.overlap.obj.conn.op (e.symm x) := by
  apply e.injective
  have hs (y : D.overlap.obj.carrier) : e (r • y) = act C.overlap.property
      (inversion k (j r)) (e y) := (backward (forgetChart C) (forgetChart D) e).scalar r y
  rw [e.apply_symm_apply, hs, h, e.apply_symm_apply, cancel_factor]

def flatPair (h : Chain C D e) : Connections k p where
  zero := C
  infinity := D
  forward := ⟨e.symm.toAddEquiv.toAddMonoidHom,
    (forward (forgetChart C) (forgetChart D) e).scalar, inverse_chain C D e h⟩
  backward := ⟨e.toAddEquiv.toAddMonoidHom,
    (backward (forgetChart C) (forgetChart D) e).scalar, h⟩
  left := e.apply_symm_apply
  right := e.symm_apply_apply

theorem flatPair_forget (h : Chain C D e) :
    forgetPair (flatPair C D e h) = pair (forgetChart C) (forgetChart D) e := rfl

end
end GLCAffineCartier.Recovery
