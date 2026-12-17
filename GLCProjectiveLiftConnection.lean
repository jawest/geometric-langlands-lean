import GLCProjectiveLiftUnits

/-! A connection on an arbitrary projective lift, written in a lifted basis.
The coordinate comparison holds on all sections. -/

namespace GLC1.ProjectiveLine.InfLine
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module (DualNumber R) M]

structure Operator (D : R → R) (q : Reduction (thick R) M) where
  op : M →+ M
  rule : ∀ s m, op (s • m) = extend D s • m + s • op m
  reduced : ∀ m, q.read (op m) = D (q.read m)

variable {D : R → R} {q : Reduction (thick R) M} [Module.Projective (DualNumber R) M]

def potential (d : Operator D q) (x : Lift q) : DualNumber R :=
  (trivialize q x).symm (d.op x.val)

theorem potential_apply (d : Operator D q) (x : Lift q) :
    potential d x • x.val = d.op x.val := (trivialize q x).apply_symm_apply _

theorem potential_zero (d : Operator D q) (one : D 1 = 0) (x : Lift q) :
    (potential d x).fst = 0 := by
  have h := coord_read q x (d.op x.val)
  rw [d.reduced, x.property, one] at h
  exact h

theorem in_basis (d : Operator D q) (x : Lift q) (s : DualNumber R) :
    d.op (s • x.val) = connection D (potential d x) s • x.val := by
  rw [d.rule, connection, add_smul, mul_comm (potential d x), mul_smul, potential_apply]

/-- A common module and its operator give the overlap intertwiner for
any pair of bases in which the two potentials have been computed. -/
theorem transport_rule (d : Operator D q) (x y : Lift q) :
    Intertwines D (potential d x) (potential d y) (ratio q x y).val := by
  intro s
  apply (trivialize q y).injective
  rw [trivialize_apply, trivialize_apply, ← in_basis,
    mul_comm _ s, mul_smul, transport, in_basis, mul_comm (ratio q x y).val.val, mul_smul, transport]

def regularOp (D : R → R) (add : ∀ a b, D (a+b) = D a + D b)
    (mul : ∀ a b, D (a*b) = a*D b + b*D a) (A : DualNumber R) (hA : A.fst = 0) :
    Operator D (regular (thick R)) where
  op := {
    toFun := connection D A
    map_zero' := by
      have h : D 0 = 0 := by simpa using (add 0 0).symm
      rw [connection, mul_zero, add_zero]
      exact TrivSqZeroExt.ext h h
    map_add' := by
      intro s t
      have h : extend D (s+t) = extend D s + extend D t :=
        TrivSqZeroExt.ext (add _ _) (add _ _)
      rw [connection, connection, connection, h, mul_add, add_add_add_comm] }
  rule s t := by
    change connection D A (s*t) = extend D s * t + s * connection D A t
    rw [connection_rule D add mul, add_comm, mul_comm t]
  reduced s := by
    change D s.fst + A.fst * s.fst = D s.fst
    rw [hA, zero_mul, add_zero]

end
end GLC1.ProjectiveLine.InfLine
