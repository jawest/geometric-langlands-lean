import GLCLaurentTranspose
import GLCProjectiveLineResidue

/-!
# Complementary twists and formal transpose on the projective-line overlap

Use the infinity-to-zero transition of the two-chart model in Laurent
coordinates. The pairing reads the coefficient of X⁻¹ in a product.
The complementary twist is −z−2, so for z = −1 the two transitions agree.
All operator comparisons here are on the full Laurent intersection.
-/

namespace GLCLaurent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

open LaurentPolynomial (T invert involutive_invert T_add)
open GLC1.ProjectiveLine
open scoped GLC1.ProjectiveLine.Sections GLC1.ProjectiveLine.Cech
variable (k : Type u) [Field k]
local notation "L" => LaurentPolynomial k

def switch (z : ℤ) : L ≃ₗ[k] L := by
  let f : L → L := fun x => invert x * T z
  have hf : Function.Involutive f := by
    intro x
    dsimp only [f]
    rw [map_mul, involutive_invert, LaurentPolynomial.invert_T, LaurentPolynomial.mul_T_assoc,
      neg_add_cancel, LaurentPolynomial.T_zero, mul_one]
  exact { toFun := f
          invFun := f
          left_inv := hf
          right_inv := hf
          map_add' := fun x y => by dsimp [f]; rw [map_add, add_mul]
          map_smul' := fun a x => by dsimp [f]; rw [map_smul, smul_mul_assoc] }

theorem switch_apply (z : ℤ) (x : L) : switch k z x = invert x * T z := rfl

theorem switch_twice (z : ℤ) (x : L) : switch k z (switch k z x) = x :=
  (switch k z).symm_apply_apply x

theorem switch_transition (z : ℤ) (s : Overlap.Line (Overlap.punctured k)) :
    Overlap.laurent k (Overlap.transition k z s) = switch k z (Overlap.laurent k s) :=
  Overlap.laurent_changeFrame k z s

open CategoryTheory Opposite AlgebraicGeometry TwoChart Twist in
/-- On every section of the full intersection, the infinity trivialization
already uses X. Invert it first to read that section in its own Y variable. -/
theorem switch_change (z : ℤ) (s : (restricted k Side.infinity).val.obj (op ⊤)) :
    coeff k (inFrame k Side.zero ⊤
      (((twist k z).change Side.infinity Side.zero).hom.val.app (op ⊤) s)) =
        switch k z (invert (coeff k (inFrame k Side.infinity ⊤ s))) := by
  rw [change_app, switch_apply, involutive_invert, map_mul]
  congr 1
  let W := Scheme.Opens.toScheme (Overlap.punctured k)
  change coeff k (W.presheaf.map (𝟙 (op ⊤)) (power k z)) = _
  rw [W.presheaf.map_id]
  exact RingEquiv.apply_symm_apply _ _

theorem switch_resPair (z : ℤ) (f g : L) :
    resPair k (switch k z f) (switch k (-z-2) g) = resPair k f g := by
  rw [resPair, switch_apply, switch_apply, mul_mul_mul_comm, ← map_mul, ← T_add,
    show z + (-z-2) = -2 by omega]
  change (invert (f*g) * AddMonoidAlgebra.single (-2) 1 : AddMonoidAlgebra k ℤ) (-1) = _
  rw [AddMonoidAlgebra.mul_single_apply, LaurentPolynomial.invert_apply, mul_one]
  rfl

/-- This is the same residue on representatives as in the Čech pairing. -/
theorem resPair_cech (n : ℕ) (s : Sections.Global k (n : ℤ)) (f : Cech.Intersection k) :
    resPair k (Sections.globalDegreeEquiv k n s).val.toLaurent (Cech.overlapCoordinate k f) =
      Residue.pairing k n s (Submodule.Quotient.mk f) :=
  (Residue.pairing_mk k n s f).symm

def twistConj (z : ℤ) : Op k ≃ₐ[k] Op k := (switch k z).algConj k

theorem twistConj_apply (z : ℤ) (F : Op k) (f : L) :
    twistConj k z F f = switch k z (F (switch k z f)) := rfl

theorem twistConj_twice (z : ℤ) (F : Op k) : twistConj k z (twistConj k z F) = F := by
  refine LinearMap.ext fun f => ?_
  rw [twistConj_apply, twistConj_apply, switch_twice, switch_twice]

theorem twistConj_eq (z : ℤ) (F : Op k) :
    twistConj k z F = mult k (T z) * conjugate k F * mult k (T (-z)) := by
  refine LinearMap.ext fun f => ?_
  rw [twistConj_apply, switch_apply, switch_apply, Module.End.mul_apply,
    Module.End.mul_apply, mult_apply, mult_apply, conjugate_apply, map_mul invert (T (-z)),
    LaurentPolynomial.invert_T, neg_neg, mul_comm (T z) (invert f), mul_comm (T z)]

theorem twistConj_order (z : ℤ) {n : ℕ} {F : Op k} (h : F ∈ orderLe k n) :
    twistConj k z F ∈ orderLe k n := by
  rw [twistConj_eq]
  have ht := order_mul k (order_mul k (mult_order_zero k (T z)) (conjugate_order k h))
    (mult_order_zero k (T (-z)))
  rwa [zero_add, add_zero] at ht

theorem twistConj_deriv (z : ℤ) :
    twistConj k z (deriv k).toLinearMap =
      -(mult k (T 2) * (deriv k).toLinearMap) + z • mult k (T 1) := by
  rw [twistConj_eq, conjugate_deriv]
  refine LinearMap.ext fun f => ?_
  simp only [Module.End.mul_apply, LinearMap.neg_apply, LinearMap.add_apply,
    LinearMap.smul_apply, mult_apply, Derivation.coeFn_coe, Derivation.leibniz,
    smul_eq_mul, deriv_T]
  have h₁ : T z * T 2 * (T (-z) : L) = T 2 := by
    rw [← T_add, ← T_add, show z+2 + -z = 2 by omega]
  have h₂ : T z * T 2 * (T (-z-1) : L) = T 1 := by
    rw [← T_add, ← T_add, show z+2 + (-z-1) = 1 by omega]
  rw [neg_smul, mul_neg, ← mul_assoc, mul_add, ← mul_assoc, h₁, mul_comm f,
    ← mul_assoc (T z * T 2) _ f, mul_neg, mul_smul_comm, h₂, neg_mul, smul_mul_assoc,
    neg_add, neg_neg]

theorem adjoint_twistConj (z : ℤ) {F G : Op k} (h : Adjoint k F G) :
    Adjoint k (twistConj k z F) (twistConj k (-z-2) G) := by
  intro f g
  calc
    _ = resPair k (F (switch k z f)) (switch k (-z-2) g) := by
      rw [← switch_resPair k z (F _) _, switch_twice, twistConj_apply]
    _ = resPair k (switch k z f) (G (switch k (-z-2) g)) := h _ _
    _ = _ := by rw [← switch_resPair k z (switch _ _ _) _, switch_twice, twistConj_apply]

def twistChange (z : ℤ) : finiteOrder k ≃ₐ[k] finiteOrder k := by
  let f := ((twistConj k z).toAlgHom.comp (finiteOrder k).val).codRestrict
    (finiteOrder k) (by
      intro F
      obtain ⟨n,h⟩ := F.property
      exact ⟨n,twistConj_order k z h⟩)
  have h : Function.Involutive f := fun F => Subtype.ext (twistConj_twice k z F.val)
  exact AlgEquiv.ofBijective f h.bijective

theorem twistChange_val (z : ℤ) (F : finiteOrder k) :
    (twistChange k z F).val = twistConj k z F.val := rfl

theorem twistChange_order (z : ℤ) (F : finiteOrder k) (n : ℕ) :
    (twistChange k z F).val ∈ orderLe k n ↔ F.val ∈ orderLe k n := by
  rw [twistChange_val]
  refine ⟨fun h => ?_,twistConj_order k z⟩
  simpa only [twistConj_twice] using twistConj_order k z h

variable [CharZero k]

theorem formalTranspose_twist (z : ℤ) (F : finiteOrder k) :
    formalTranspose k (twistChange k z F) =
      twistChange k (-z-2) (formalTranspose k F) :=
  Subtype.ext (adjoint_unique k (formalTranspose_spec k _)
    (adjoint_twistConj k z (formalTranspose_spec k F)))

/-- Matching a pair of finite-order Laurent operators is equivalent to
matching their formal transposes for the complementary twist. -/
theorem formalTranspose_matching (z : ℤ) (F G : finiteOrder k) :
    F = twistChange k z G ↔
      formalTranspose k F = twistChange k (-z-2) (formalTranspose k G) := by
  rw [← formalTranspose_twist]
  exact ((transposeEquiv k).injective.eq_iff).symm

theorem formalTranspose_half (F : finiteOrder k) :
    formalTranspose k (twistChange k (-1) F) =
      twistChange k (-1) (formalTranspose k F) :=
  formalTranspose_twist k (-1) F

open GLCPolynomialWeyl (Weyl X D differentialEquiv)
local notation "P" => GLCPolynomialWeyl.finiteOrder k

omit [CharZero k] in
/-- Transposing a polynomial operator introduces no Laurent denominators. -/
theorem adjoint_polynomial (a : Weyl k) :
    ∃ b : Weyl k, Adjoint k (action k a) (action k b) := by
  induction a using GLCPolynomialWeyl.induction with
  | scalar c =>
    refine ⟨algebraMap k _ c, ?_⟩
    rw [AlgHom.commutes, ← (mult k).commutes]
    exact adjoint_mult k _
  | coord => exact ⟨X k, by rw [action_X]; exact adjoint_mult k _⟩
  | diff => exact ⟨-D k, by rw [map_neg, action_D]; exact adjoint_deriv k⟩
  | mul a b ha hb =>
    obtain ⟨a',ha'⟩ := ha
    obtain ⟨b',hb'⟩ := hb
    exact ⟨b' * a', by rw [map_mul, map_mul]; exact adjoint_mul k ha' hb'⟩
  | add a b ha hb =>
    obtain ⟨a',ha'⟩ := ha
    obtain ⟨b',hb'⟩ := hb
    exact ⟨a' + b', by rw [map_add, map_add]; exact adjoint_add k ha' hb'⟩

def chartTranspose (F : P) : P :=
  differentialEquiv k (adjoint_polynomial k ((differentialEquiv k).symm F)).choose

theorem restrict_chartTranspose (F : P) :
    restrict k (chartTranspose k F) = formalTranspose k (restrict k F) := by
  symm
  apply Subtype.ext
  apply adjoint_unique k (formalTranspose_spec k _)
  rw [chartTranspose, restrict_weyl]
  exact (adjoint_polynomial k ((differentialEquiv k).symm F)).choose_spec

theorem chartTranspose_twice (F : P) : chartTranspose k (chartTranspose k F) = F := by
  apply restrict_injective k
  rw [restrict_chartTranspose, restrict_chartTranspose, formalTranspose_twice]

theorem chartTranspose_mul (F G : P) :
    chartTranspose k (F * G) = chartTranspose k G * chartTranspose k F := by
  apply restrict_injective k
  rw [restrict_chartTranspose, map_mul, formalTranspose_mul, map_mul,
    restrict_chartTranspose, restrict_chartTranspose]

/-- The overlap condition for actual polynomial chart operators, in both directions. -/
theorem chartTranspose_matching (z : ℤ) (F G : P) :
    restrict k F = twistChange k z (restrict k G) ↔
      restrict k (chartTranspose k F) =
        twistChange k (-z-2) (restrict k (chartTranspose k G)) := by
  rw [restrict_chartTranspose, restrict_chartTranspose]
  exact formalTranspose_matching k z _ _

theorem chartTranspose_half (F G : P) :
    restrict k F = twistChange k (-1) (restrict k G) ↔
      restrict k (chartTranspose k F) =
        twistChange k (-1) (restrict k (chartTranspose k G)) :=
  chartTranspose_matching k (-1) F G

end
end GLCLaurent
