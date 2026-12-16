import GLCAmitsurTensor
import GLCAffineFiniteProjective

/-!
# Descent of duals for supplied finite projective coactions

The base dual extends to the actual B-linear dual via recovery of the
original module. This determines the coaction on that dual. Evaluation
and coevaluation are compatible maps and agree with the downstairs
maps on invariants. We check the two triangle identities by contraction.
-/

open TensorProduct
open GLCAffineFiniteProjective (contract)
open GLCAmitsurModuleCategory (Coact Hom)
open GLCAmitsurCoaction (Datum)
open GLCAmitsurEffective (recover canonical)
open GLCAmitsurRoundTrip
open GLCAmitsurTensor (tensor tensorIso tensorIso_tmul scalar unitIso)

namespace GLCAmitsurDual
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

section Contractions
variable (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]

/-- The order is dual first, original module second. -/
def ev : Module.Dual R M ⊗[R] M →ₗ[R] R :=
  TensorProduct.lift (LinearMap.id : Module.Dual R M →ₗ[R] Module.Dual R M)

theorem ev_tmul (f : Module.Dual R M) (x : M) : ev R M (f ⊗ₜ[R] x) = f x := rfl

/-- Contract the dual factor of the coevaluation against an input vector. -/
def onModule := contract R M (Module.Dual R M)
  ((ev R M).comp (TensorProduct.comm R M (Module.Dual R M)).toLinearMap)

/-- Contract the vector factor against an input functional. -/
def onDual := (contract R (Module.Dual R M) M (ev R M)).comp
  (TensorProduct.comm R M (Module.Dual R M)).toLinearMap

theorem onModule_tmul (x : M) (f : Module.Dual R M) (y : M) :
    onModule R M (x ⊗ₜ[R] f) y = f y • x := rfl

theorem onDual_tmul (x : M) (f g : Module.Dual R M) :
    onDual R M (x ⊗ₜ[R] f) g = g x • f := rfl

/-- The two contractions are transposes, even without finite projectivity. -/
theorem transpose (z : M ⊗[R] Module.Dual R M) (f : Module.Dual R M) (x : M) :
    onDual R M z f x = f (onModule R M z x) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul y g =>
    rw [onDual_tmul, onModule_tmul, LinearMap.smul_apply, map_smul, smul_eq_mul,
      smul_eq_mul, mul_comm]

variable [Module.Finite R M] [Module.Projective R M]

private theorem family :
    ∃ k : ℕ, ∃ x : Fin k → M, ∃ f : Fin k → Module.Dual R M, ∀ y : M, ∑ i, f i y • x i = y := by
  obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin' R M
  obtain ⟨j, hj⟩ := s.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  refine ⟨k, fun i => s (Pi.basisFun R (Fin k) i), fun i => (LinearMap.proj i).comp j, fun y => ?_⟩
  have h := congrArg s ((Pi.basisFun R (Fin k)).sum_repr (j y))
  simp only [map_sum, map_smul, Pi.basisFun_repr] at h
  exact h.trans (LinearMap.congr_fun hj y)

/-- A dual family exists by projectivity, with no choice of a basis for M. -/
private theorem exists_coev : ∃ z : M ⊗[R] Module.Dual R M, onModule R M z = LinearMap.id := by
  obtain ⟨k, x, f, h⟩ := family R M
  refine ⟨∑ i, x i ⊗ₜ[R] f i, LinearMap.ext fun y => ?_⟩
  rw [map_sum, LinearMap.sum_apply]
  exact h y

/-- The value of coevaluation at one. -/
def coev : M ⊗[R] Module.Dual R M := (exists_coev R M).choose

theorem triangle_module : onModule R M (coev R M) = LinearMap.id :=
  (exists_coev R M).choose_spec

theorem triangle_dual : onDual R M (coev R M) = LinearMap.id := by
  refine LinearMap.ext fun f => LinearMap.ext fun y => ?_
  rw [transpose, triangle_module]
  rfl

/-- Independence of the choice of finite dual family. -/
theorem coev_unique (z : M ⊗[R] Module.Dual R M) (h : onModule R M z = LinearMap.id) :
    z = coev R M := by
  obtain ⟨k, x, f, hf⟩ := family R M
  have expand (t : M ⊗[R] Module.Dual R M) :
      (∑ i, onModule R M t (x i) ⊗ₜ[R] f i) = t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, add_tmul, Finset.sum_add_distrib, ha, hb]
    | tmul y g =>
      simp only [onModule_tmul, TensorProduct.smul_tmul, ← tmul_sum]
      congr 1
      refine LinearMap.ext fun a => ?_
      have h' := congrArg g (hf a)
      simp only [map_sum, map_smul, smul_eq_mul] at h'
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm (g _)]
      exact h'
  rw [← expand z, ← expand (coev R M), h, triangle_module]

end Contractions

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [Module.FaithfullyFlat A B] (P : Coact A B)

local notation "I[" X "]" => GLCAmitsurTensor.Inv X
local notation "D" => Module.Dual A I[P]
local notation "U" => Module.Dual B P.carrier

/-- The invariant vectors generate over B by flat recovery. -/
theorem check_on_fixed {S : Type u} [AddCommGroup S] [Module B S]
    (f g : P.carrier →ₗ[B] S) (h : ∀ x : I[P], f x.val = g x.val) : f = g := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨w, rfl⟩ := (recover A B P.carrier P.datum).surjective y
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul b x => rw [GLCAmitsurEffective.recover_tmul, map_smul, map_smul, h]

/-- Extend evaluation and pull its second argument back along recovery. -/
def dualMap : B ⊗[A] D →ₗ[B] U :=
  (TensorProduct.curry (GLCAffinePairing.extendPairing A B D I[P] (ev A I[P]))).compl₂
    (recover A B P.carrier P.datum).symm.toLinearMap

theorem dualMap_tmul (b : B) (f : D) (x : I[P]) :
    dualMap P (b ⊗ₜ[A] f) x.val = b * algebraMap A B (f x) := by
  have h : (recover A B P.carrier P.datum).symm x.val = 1 ⊗ₜ[A] x := by
    apply (recover A B P.carrier P.datum).injective
    rw [LinearEquiv.apply_symm_apply, GLCAmitsurEffective.recover_tmul, one_smul]
  rw [dualMap, LinearMap.compl₂_apply, LinearEquiv.coe_coe, h, curry_apply,
    GLCAffinePairing.extendPairing_tmul, mul_one, ev_tmul]

variable [Module.Finite B P.carrier] [Module.Projective B P.carrier]

local instance fixedFinite : Module.Finite A I[P] :=
  (GLCFiniteDescent.finite_projective_invariants A B P.carrier P.datum
    inferInstance inferInstance).1

local instance fixedProjective : Module.Projective A I[P] :=
  (GLCFiniteDescent.finite_projective_invariants A B P.carrier P.datum
    inferInstance inferInstance).2

/-- A finite dual family gives the two inverse identities for the canonical map. -/
theorem dualMap_bijective : Function.Bijective (dualMap P) := by
  obtain ⟨k, x, f, hf⟩ := family A I[P]
  let back : U → B ⊗[A] D := fun g => ∑ i, g (x i).val ⊗ₜ[A] f i
  have left : Function.LeftInverse back (dualMap P) := by
    intro z
    unfold back
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, add_tmul, Finset.sum_add_distrib, hz, hw]
    | tmul b g =>
      have hd : (∑ i, g (x i) • f i) = g := by
        refine LinearMap.ext fun a => ?_
        have h := congrArg g (hf a)
        simp only [map_sum, map_smul, smul_eq_mul] at h
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm (g _)]
        exact h
      simp only [dualMap_tmul, mul_comm b, ← Algebra.smul_def, TensorProduct.smul_tmul,
        ← tmul_sum, hd]
  have right : Function.RightInverse back (dualMap P) := by
    intro g
    apply check_on_fixed P
    intro y
    have h := congrArg ((g.restrictScalars A).comp (GLCAmitsurCoaction.invariants A B P.carrier P.datum).subtype) (hf y)
    simp only [map_sum, map_smul, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.restrictScalars_apply, Algebra.smul_def] at h
    simp only [back, map_sum, LinearMap.sum_apply, dualMap_tmul, mul_comm (g _)]
    exact h
  exact ⟨left.injective, right.surjective⟩

/-- The recovered base dual extends canonically to the actual linear dual. -/
def dualEquiv : B ⊗[A] D ≃ₗ[B] U := LinearEquiv.ofBijective (dualMap P) (dualMap_bijective P)


/-- Transport along the dual comparison, with the inverse on the input. -/
def dualRho : U →ₗ[B] B ⊗[A] U :=
  (AlgebraTensorModule.lTensor B B ((dualEquiv P).toLinearMap.restrictScalars A)).comp
    ((canonical A B D).rho.comp (dualEquiv P).symm.toLinearMap)

theorem dualRho_tmul (b : B) (f : D) :
    dualRho P (dualEquiv P (b ⊗ₜ[A] f)) = b ⊗ₜ[A] dualEquiv P (1 ⊗ₜ[A] f) := by
  simp only [dualRho, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    GLCAmitsurEffective.canonical_tmul, AlgebraTensorModule.lTensor_tmul, LinearMap.restrictScalars_apply]

/-- The linear dual itself carries the transported coaction. -/
def dual : Coact A B where
  carrier := U
  datum := {
    rho := dualRho P
    counit_rho := by
      intro g
      obtain ⟨w, rfl⟩ := (dualEquiv P).surjective g
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul b f =>
        rw [dualRho_tmul, GLCAmitsurCoaction.counit_tmul, ← map_smul, TensorProduct.smul_tmul']
        change dualEquiv P ((b * 1) ⊗ₜ[A] f) = _
        rw [mul_one]
    coassoc := by
      intro g
      obtain ⟨w, rfl⟩ := (dualEquiv P).surjective g
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul b f =>
        rw [dualRho_tmul, AlgebraTensorModule.lTensor_tmul, LinearMap.restrictScalars_apply,
          dualRho_tmul]
        rfl }

theorem dualEquiv_compatible :
    Preserves A B (canonical A B D) (dual P).datum (dualEquiv P).toLinearMap := by
  intro z
  change dualRho P (dualEquiv P z) = _
  rw [dualRho, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rfl

/-- Compatibility with the specified extension equivalence determines the coaction. -/
theorem dual_unique (E : Datum A B U)
    (h : Preserves A B (canonical A B D) E (dualEquiv P).toLinearMap) :
    E = (dual P).datum := by
  have he : E.rho = (dual P).datum.rho := by
    refine LinearMap.ext fun g => ?_
    obtain ⟨w, rfl⟩ := (dualEquiv P).surjective g
    exact (h w).trans (dualEquiv_compatible P w).symm
  cases E
  cases he
  rfl

/-- Duality preserves finite projectivity on the cover. -/
theorem dual_finite_projective :
    Module.Finite B (dual P).carrier ∧ Module.Projective B (dual P).carrier :=
  GLCAffineFiniteProjective.finite_projective_of_contract_eq_id B U P.carrier
    (ev B P.carrier) ((TensorProduct.comm B P.carrier U) (coev B P.carrier))
    (triangle_dual B P.carrier)

/-- The actual invariant dual identifies with the dual of the invariants. -/
def dualIso : D ≃ₗ[A] I[dual P] :=
  GLCAmitsurTensor.compare (dual P) (M := D) (dualEquiv P) (dualEquiv_compatible P)

/-- The descended evaluation formula on the two invariant arguments. -/
theorem dualIso_apply (f : D) (x : I[P]) :
    (show U from (dualIso P f).val) x.val = algebraMap A B (f x) := by
  change dualMap P (1 ⊗ₜ[A] f) x.val = _
  rw [dualMap_tmul, one_mul]

/-- Recovery of the invariant comparison is exactly the dual extension equivalence. -/
theorem recover_dual (z : B ⊗[A] D) :
    recover A B (dual P).carrier (dual P).datum
      (AlgebraTensorModule.lTensor B B (dualIso P).toLinearMap z) = dualEquiv P z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b f =>
    change b • dualEquiv P (1 ⊗ₜ[A] f) = _
    rw [← map_smul, TensorProduct.smul_tmul']
    change dualEquiv P ((b * 1) ⊗ₜ[A] f) = _
    rw [mul_one]

end
end GLCAmitsurDual
