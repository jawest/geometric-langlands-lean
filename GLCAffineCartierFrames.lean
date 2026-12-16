import GLCAffineCartierLeibniz

/-! Forgetting the connection retains the actual localization frames and transitions. -/

open CategoryTheory Polynomial GLCAffineOperator
namespace GLCAffineCartier.Regular
open Punctured TwoChart Geometry
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {p : ℕ}
local notation "B" => AwayX k

def underlyingFunctor (k : Type u) [Field k] (p : ℕ) :
    Differential k p ⥤ ModuleCat.{u} k[X] where
  obj P := ModuleCat.of k[X] P.carrier
  map {P Q} f := ModuleCat.ofHom (X := ModuleCat.of k[X] P.carrier)
    (Y := ModuleCat.of k[X] Q.carrier) f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

def localForget (P : (upstairs k p).FullSubcategory) : (downstairs k).FullSubcategory :=
  ⟨(underlyingFunctor k p).obj P.obj, P.property⟩

def forgetChange {P Q : (upstairs k p).FullSubcategory} (a : DifferentialChange P Q) :
    Change (localForget P) (localForget Q) := ⟨a.hom, a.scalar⟩

variable [CharP k p] [NeZero p]

def forgetChart (C : Chart (diffOpen k p)) : Chart (baseOpen k) where
  affine := (underlyingFunctor k p).obj C.affine
  overlap := localForget C.overlap
  frame := (downstairs k).isoMk (((upstairs k p).ι ⋙ underlyingFunctor k p).mapIso C.frame)

def forgetPair (P : Connections k p) : Modules k where
  zero := forgetChart P.zero
  infinity := forgetChart P.infinity
  forward := forgetChange P.forward
  backward := forgetChange P.backward
  left := P.left
  right := P.right

theorem chart_comm (C : Chart (diffOpen k p)) (x : C.affine.carrier) :
    chartValue (forgetChart C) (C.affine.conn.op x) =
      C.overlap.obj.conn.op (chartValue (forgetChart C) x) := by
  let f := (upstairs k p).ι.map C.frame.inv
  exact (congrArg f.hom ((chartMap C.affine).comm x)).trans (f.comm _)

omit [NeZero p] in
theorem power_closed {R : Type u} [CommRing R] [Algebra k R] (d : Derivation k R R)
    (a : R) : d (a ^ p) = 0 := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k p, zero_smul]

def scalar (k : Type u) [Field k] (p : ℕ) [CharP k p] : Operator k[X] p k[X] where
  op := derivative'.toLinearMap.toAddMonoidHom
  power a b := by
    change derivative' (a ^ p * b) = a ^ p • derivative' b
    rw [Derivation.leibniz, power_closed, smul_zero, add_zero]

def affine (P : Differential k p) : Operator k[X] p ((underlyingFunctor k p).obj P) where
  op := P.conn.op.toAddMonoidHom
  power a x := by
    change P.conn.op (a ^ p • x) = a ^ p • P.conn.op x
    rw [P.conn.leibniz, power_closed, zero_smul, zero_add]

def chartAction (C : Chart (diffOpen k p)) :=
  action (forgetChart C).affine (affine C.affine)

def laurentOp (C : Chart (diffOpen k p)) : Operator B p (laurentModule (forgetChart C)) where
  op := C.overlap.obj.conn.op.toAddMonoidHom
  power a x := by
    change C.overlap.obj.conn.op (act C.overlap.property (a ^ p) x) =
      act C.overlap.property (a ^ p) (C.overlap.obj.conn.op x)
    rw [act_leibniz, power_closed, map_zero, LinearMap.zero_apply, zero_add]

def overlapAction (C : Chart (diffOpen k p)) :=
  action (laurentModule (forgetChart C)) (laurentOp C)

def factor (k : Type u) [Field k] : AwayX k :=
  algebraMap k[X] (AwayX k) (-(X : k[X]) ^ 2)

theorem reverse_comm (P : Connections k p) (x : P.infinity.affine.carrier) :
    reverseChange (forgetPair P) (chartValue (forgetChart P.infinity) (P.infinity.affine.conn.op x)) =
    factor k • (laurentOp P.zero).op
      (reverseChange (forgetPair P) (chartValue (forgetChart P.infinity) x)) := by
  rw [chart_comm]
  let b : DifferentialChange P.infinity.overlap P.zero.overlap := P.backward
  exact (b.chain (chartValue (forgetChart P.infinity) x)).trans
    (act_polynomial P.zero.overlap.property (-(X : k[X]) ^ 2) _).symm

end
end GLCAffineCartier.Regular
