import GLCJetTenLeibniz

/-! Characterize the tensor connection by its action on pure tensors.
Any flat operator with this action has the prescribed transport. -/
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

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
  {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {m n l : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype l] [DecidableEq l] {s : Set R} {A : s → Type}
  [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] [∀ i, Algebra R (A i)]
  [∀ i, IsScalarTower k R (A i)] [∀ i, Algebra ℚ (A i)]
variable (F : Cover k R M m s A) (G : Cover k R N n s A)
  (K : Cover k R (M ⊗[R] N) l s A)
  (C : FlatOp k R M) (D : FlatOp k R N) (T : FlatOp k R (M ⊗[R] N))

theorem formula_unique {T U : FlatOp k R (M ⊗[R] N)}
    (ht : Formula C.op D.op T.op) (hu : Formula C.op D.op U.op) : T = U := by
  apply flat_ext
  apply AddMonoidHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ a b => rw [map_add,map_add,a,b]
  | tmul x y => rw [ht,hu]

theorem calculated :
    Formula C.op D.op (extract K (tensor (build F C) (build G D))).op := by
  have h : Formula (extract F (build F C)).op (extract G (build G D)).op
      (extract K (tensor (build F C) (build G D))).op :=
    first (build F C) (build G D)
  rwa [extract_build,extract_build] at h

include F G K in
theorem exists_tensor : ∃! U : FlatOp k R (M ⊗[R] N), Formula C.op D.op U.op :=
  ⟨_,calculated F G K C D,fun _ h => formula_unique C D h (calculated F G K C D)⟩

theorem transport_eq (h : Formula C.op D.op T.op) (d : ℕ) :
    (build K T).iso d = pairIso (build F C) (build G D) d := by
  have same := formula_unique C D h (calculated F G K C D)
  have op_eq := (extract_build K T).trans same
  apply order_ext K (build K T) (tensor (build F C) (build G D)) d
  exact first_ext _ _ ((build K T).normal 1) ((tensor (build F C) (build G D)).normal 1)
    (congrArg FlatOp.op op_eq)

end
end GLCJet.Tower.Ten
