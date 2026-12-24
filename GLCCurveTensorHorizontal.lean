import GLCCurveTensorOverlap

/-!
# Tensor transitions and the connection on a double localization

Apply the two Leibniz summands to the already restricted factors before
applying pairTensor. The horizontal map is the middle factor of tensorTransition.
The diagonal identity is proved for tensorTransition itself.
-/

open TensorProduct GLCCurvePairwise GLCCurveConnectionGlue
namespace GLCCurveDescent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 45000
set_option maxRecDepth 5000

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

section Change
variable {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  (e : M ≃ₗ[A] N) (C : M →+ (Ω[A⁄k] ⊗[A] M))

def carry (C : M →+ (Ω[A⁄k] ⊗[A] M)) : N →+ (Ω[A⁄k] ⊗[A] N) :=
  (e.toLinearMap.lTensor (Ω[A⁄k])).toAddMonoidHom.comp (C.comp e.symm.toLinearMap.toAddMonoidHom)

theorem carry_rule (h : Leibniz k A M C) : Leibniz k A N (carry e C) := by
  intro a y
  change e.toLinearMap.lTensor (Ω[A⁄k]) (C (e.symm (a • y))) = a • e.toLinearMap.lTensor (Ω[A⁄k]) (C (e.symm y)) + _
  rw [map_smul, h, map_add, map_smul, LinearMap.lTensor_tmul,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

theorem carry_forward : Horizontal (k := k) (A := A) C (carry e C) e.toLinearMap := by
  intro x
  change e.toLinearMap.lTensor (Ω[A⁄k]) (C (e.symm (e x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem carry_back : Horizontal (k := k) (A := A) (carry e C) C e.symm.toLinearMap := by
  intro y
  change C (e.symm y) = e.symm.toLinearMap.lTensor (Ω[A⁄k]) (e.toLinearMap.lTensor (Ω[A⁄k]) (C (e.symm y)))
  generalize C (e.symm y) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]
  | tmul ω x => simp

end Change

section Tensor
variable {M N P Q : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
  {C : M →+ (Ω[A⁄k] ⊗[A] M)} {D : N →+ (Ω[A⁄k] ⊗[A] N)}
  {E : P →+ (Ω[A⁄k] ⊗[A] P)} {H : Q →+ (Ω[A⁄k] ⊗[A] Q)}
  (c : Leibniz k A M C) (d : Leibniz k A N D) (e : Leibniz k A P E) (h : Leibniz k A Q H)

theorem product_horizontal {f : M ≃ₗ[A] P} {g : N ≃ₗ[A] Q}
    (hf : Horizontal C E f.toLinearMap) (hg : Horizontal D H g.toLinearMap) :
    Horizontal (tensorConnection C D c d) (tensorConnection E H e h)
      (TensorProduct.congr f g).toLinearMap := by
  simp only [Horizontal, LinearEquiv.coe_coe] at hf hg
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x y =>
    rw [LinearEquiv.coe_coe, TensorProduct.congr_tmul, tensorConnection_tmul,
      tensorConnection_tmul, hf x, hg y, map_add]
    apply congrArg₂ (· + ·)
    · generalize C x = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, add_tmul, ha, hb]
      | tmul ω m => rfl
    · generalize D y = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, tmul_add, ha, hb]
      | tmul ω m => rfl
end Tensor

variable {s : Set A} (R : s → Type u) [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)] (i j : s) (X Y : Charts k R)

def overlapProduct :
    ((R i ⊗[A] X.M j) ⊗[A] (R i ⊗[A] Y.M j)) →+
    (Ω[A⁄k] ⊗[A] ((R i ⊗[A] X.M j) ⊗[A] (R i ⊗[A] Y.M j))) :=
  tensorConnection _ _ (twice_rule R X.M X.op X.rule i j) (twice_rule R Y.M Y.op Y.rule i j)

theorem transition_horizontal :
    Horizontal (k := k) (A := A) (M := ((R i ⊗[A] X.M j) ⊗[A] (R i ⊗[A] Y.M j)))
      (N := ((R j ⊗[A] X.M i) ⊗[A] (R j ⊗[A] Y.M i))) (overlapProduct R i j X Y) (overlapProduct R j i X Y)
      (TensorProduct.congr (X.T.map i j) (Y.T.map i j)).toLinearMap := by
    exact product_horizontal (f := X.T.map i j) (g := Y.T.map i j) (twice_rule R X.M X.op X.rule i j)
      (twice_rule R Y.M Y.op Y.rule i j) (twice_rule R X.M X.op X.rule j i)
      (twice_rule R Y.M Y.op Y.rule j i) (X.hor i j) (Y.hor i j)

theorem chart_diagonal (x : R i ⊗[A] X.M i) : X.T.map i i x = x := by
  apply (IsLocalization.moduleLid (.powers i.val) (R i) (X.M i)).injective
  have h : ∀ y : R i ⊗[A] X.M i, IsLocalization.moduleLid (.powers i.val) (R i) (X.M i) y =
      GLCAmitsurCoaction.counit A (R i) (X.M i) y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul a m => rfl
  rw [h, h, X.T.diagonal]

theorem transition_diagonal (z : R i ⊗[A] (X.M i ⊗[R i] Y.M i)) :
    tensorTransition R i i X Y z = z := by
  obtain ⟨t, rfl⟩ := (pairTensor R i i (X.M i) (Y.M i)).surjective z
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x y => rw [tensorTransition_pair, chart_diagonal, chart_diagonal]

end
end GLCCurveDescent
