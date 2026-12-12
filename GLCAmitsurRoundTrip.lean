import GLCAmitsurEffective

/-!
# The round trip for scalar extension and coaction invariants

The invariant module of the canonical coaction is the original base
module under faithful flatness. Coaction-preserving maps restrict to
invariants, and the reconstruction is natural for these maps.
-/

open TensorProduct
open GLCAmitsurCoaction (Datum invariants)
open GLCAmitsurEffective (canonical recover)
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCAmitsurRoundTrip

universe u v w z y

variable (A : Type u) (B : Type v)
  [CommRing A] [CommRing B] [Algebra A B]

local notation "E[" X "]" => (B ⊗[A] X)

section Base

variable (M : Type w) [AddCommGroup M] [Module A M]

/-- Insert one to place a base element in the invariant module. -/
noncomputable def baseInclusion : M →ₗ[A] invariants A B E[M] (canonical A B M) :=
  (GLCAmitsurModule.unit A B M).codRestrict _ (fun _ => rfl)

variable [Module.FaithfullyFlat A B]

/-- Invariants of the canonical coaction recover the original base module. -/
noncomputable def baseEquiv : M ≃ₗ[A] invariants A B E[M] (canonical A B M) :=
  LinearEquiv.ofBijective (baseInclusion A B M) ⟨
    fun _ _ h => GLCAmitsurModule.unit_injective A B M (congrArg Subtype.val h),
    fun x => by
      have h : GLCAmitsurModule.faceOne A B M x.val = GLCAmitsurModule.faceZero A B M x.val :=
        x.property
      obtain ⟨m, hm, _⟩ := (GLCAmitsurModule.equalizer A B M x.val).mp h.symm
      exact ⟨m, Subtype.ext hm⟩⟩

@[simp] theorem baseEquiv_val (m : M) :
    (baseEquiv A B M m).val = 1 ⊗ₜ[A] m := rfl

/-- The two reconstruction comparisons cancel on the scalar extension. -/
theorem roundTrip (x : E[M]) :
    recover A B E[M] (canonical A B M)
      (AlgebraTensorModule.lTensor B B (baseEquiv A B M).toLinearMap x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b m =>
    simp only [AlgebraTensorModule.lTensor_tmul, GLCAmitsurEffective.recover_tmul,
      LinearEquiv.coe_toLinearMap, baseEquiv_val, TensorProduct.smul_tmul']
    change (b * 1) ⊗ₜ[A] m = _
    rw [mul_one]
  | add x y hx hy => simp only [map_add, hx, hy]

end Base

section Naturality

variable {P : Type w} {Q : Type z} {T : Type y}
  [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]
  [AddCommGroup Q] [Module A Q] [Module B Q] [IsScalarTower A B Q]
  [AddCommGroup T] [Module A T] [Module B T] [IsScalarTower A B T]

/-- A morphism of coactions is a B-linear map commuting with the specified coactions. -/
def Preserves (D : Datum A B P) (D' : Datum A B Q) (f : P →ₗ[B] Q) : Prop :=
  ∀ p, D'.rho (f p) =
    AlgebraTensorModule.lTensor B B (f.restrictScalars A) (D.rho p)

theorem preserves_id (D : Datum A B P) : Preserves A B D D LinearMap.id := by
  intro p
  change D.rho p = AlgebraTensorModule.lTensor B B (LinearMap.id : P →ₗ[A] P) (D.rho p)
  rw [AlgebraTensorModule.lTensor_id, LinearMap.id_apply]

theorem preserves_comp {D : Datum A B P} {D' : Datum A B Q} {D'' : Datum A B T}
    {f : P →ₗ[B] Q} {g : Q →ₗ[B] T}
    (hf : Preserves A B D D' f) (hg : Preserves A B D' D'' g) :
    Preserves A B D D'' (g.comp f) := by
  intro x
  rw [LinearMap.comp_apply, hg, hf, LinearMap.restrictScalars_comp,
    AlgebraTensorModule.lTensor_comp, LinearMap.comp_apply]

variable {D : Datum A B P} {D' : Datum A B Q} {D'' : Datum A B T}

/-- Restrict a morphism of coactions to the invariant A-modules. -/
noncomputable def mapInvariants (f : P →ₗ[B] Q) (h : Preserves A B D D' f) :
    invariants A B P D →ₗ[A] invariants A B Q D' :=
  ((f.restrictScalars A).comp (invariants A B P D).subtype).codRestrict _ (fun p => by
    change D'.rho (f p.val) = 1 ⊗ₜ[A] f p.val
    have hp : D.rho p.val = 1 ⊗ₜ[A] p.val := p.property
    rw [h, hp, AlgebraTensorModule.lTensor_tmul, LinearMap.restrictScalars_apply])

@[simp] theorem mapInvariants_val (f : P →ₗ[B] Q) (h : Preserves A B D D' f)
    (p : invariants A B P D) : (mapInvariants A B f h p).val = f p.val := rfl

@[simp] theorem mapInvariants_id :
    mapInvariants A B LinearMap.id (preserves_id A B D) = LinearMap.id := rfl

theorem mapInvariants_comp {f : P →ₗ[B] Q} {g : Q →ₗ[B] T}
    (hf : Preserves A B D D' f) (hg : Preserves A B D' D'' g) :
    mapInvariants A B (g.comp f) (preserves_comp A B hf hg) =
      (mapInvariants A B g hg).comp (mapInvariants A B f hf) := rfl

/-- The reconstruction is natural on arbitrary coaction-preserving linear maps. -/
theorem recover_natural [Module.Flat A B] (f : P →ₗ[B] Q) (h : Preserves A B D D' f)
    (x : E[invariants A B P D]) :
    recover A B Q D' (AlgebraTensorModule.lTensor B B (mapInvariants A B f h) x) =
      f (recover A B P D x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b p =>
    simp only [AlgebraTensorModule.lTensor_tmul, GLCAmitsurEffective.recover_tmul,
      mapInvariants_val, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

end Naturality

section CanonicalMaps

variable {M : Type w} {N : Type z} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

theorem canonical_preserves (f : M →ₗ[A] N) :
    Preserves A B (canonical A B M) (canonical A B N) (AlgebraTensorModule.lTensor B B f) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b m => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Recovery of the base module is also natural in the original A-linear map. -/
theorem baseEquiv_natural [Module.FaithfullyFlat A B] (f : M →ₗ[A] N) (m : M) :
    mapInvariants A B (AlgebraTensorModule.lTensor B B f) (canonical_preserves A B f)
      (baseEquiv A B M m) = baseEquiv A B N (f m) :=
  Subtype.ext rfl

end CanonicalMaps

end GLCAmitsurRoundTrip
