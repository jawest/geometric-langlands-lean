import GLCAffineLocalizedBaseChange

/-! The affine base-change morphism to the pushforward of the extended tilde sheaf. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCAffineLocalizedBaseChange
namespace GLCAffineTildeBaseChangeMap
noncomputable section
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable (M : ModuleCat.{u} R)
set_option warningAsError true
set_option maxHeartbeats 1500000

local notation "SpecR" => Spec (CommRingCat.of R)
local notation "F" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "T" => GLCAffineLocalizedBaseChange.Over (S := S) M

/-- Apply the prime-localized comparison, preserving the local fraction charts. -/
def onSections (U : (SpecR).Opens) :
    (tilde M).val.obj (op U) → ((push F).obj (tilde T)).val.obj (op U) :=
  fun s => ⟨fun p => atPrime M p.1 (s.1 ⟨Base p.1, p.2⟩), fun y => by
    obtain ⟨V, hy, i, m, d, h⟩ := s.2 ⟨Base y.1, y.2⟩
    refine ⟨F ⁻¹ᵁ V, hy, (Opens.map (F).base).map i, 1 ⊗ₜ[R] m, algebraMap R S d, fun p => ?_⟩
    have hh := h ⟨Base p.1, p.2⟩
    refine ⟨hh.1, ?_⟩
    change (algebraMap R S d) • atPrime M p.1 (s.1 (i ⟨Base p.1, p.2⟩)) =
      LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl T (1 ⊗ₜ[R] m)
    have hd : d ∈ (Base (R := R) p.1).asIdeal.primeCompl := hh.1
    have he : s.1 (i ⟨Base p.1, p.2⟩) = LocalizedModule.mk m ⟨d, hd⟩ := by
      symm
      rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk'_eq_iff]
      exact hh.2.symm
    rw [he, atPrime_fraction]
    change (denom p.1 ⟨d, hd⟩) • LocalizedModule.mk (1 ⊗ₜ[R] m) (denom p.1 ⟨d, hd⟩) = _
    rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk'_cancel']⟩

/-- The maps are linear over the structure sheaf on the source via the actual ring map. -/
def onSectionsLinear (U : (SpecR).Opens) :
    (tilde M).val.obj (op U) →ₗ[((SpecR).ringCatSheaf.val.obj (op U))]
      ((push F).obj (tilde T)).val.obj (op U) where
  toFun := onSections M U
  map_add' s t := Subtype.eq (funext fun p => by
    letI : Module R (Target M p.1) := Module.compHom (Target M p.1) (algebraMap R S)
    exact (atPrime M p.1).map_add _ _)
  map_smul' r s := by
    apply Subtype.eq
    funext p
    let q : U := ⟨Base p.1, p.2⟩
    let a : Localization.AtPrime q.1.asIdeal := r.1 q
    change atPrime M p.1 (a • s.1 q) = localScalars p.1 a • atPrime M p.1 (s.1 q)
    exact atPrime_local_smul M p.1 _ _

/-- The actual affine comparison into the pushforward of the tilde of the tensor extension. -/
def toPush : tilde M ⟶ (push F).obj (tilde T) where
  val :=
    { app := fun U => ModuleCat.ofHom (X := (tilde M).val.obj U)
        (Y := ((push F).obj (tilde T)).val.obj U) (onSectionsLinear M U.unop)
      naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        exact Subtype.eq (funext fun _ => rfl) }

theorem toPush_fraction (U : (SpecR).Opens) (m : M) (d : R)
    (h : ∀ p ∈ U, d ∈ (p : PrimeSpectrum.Top R).asIdeal.primeCompl) :
    (toPush (S := S) M).val.app (op U) (Tilde.const M m d U h) =
      Tilde.const T (1 ⊗ₜ[R] m) (algebraMap R S d) (F ⁻¹ᵁ U)
        (fun p hp => h (Base p) hp) := by
  apply Subtype.eq
  funext p
  exact atPrime_fraction M p.1 m ⟨d, h (Base p.1) p.2⟩

/-- The adjoint comparison, with no isomorphism assertion for arbitrary modules yet. -/
def pullToTensor : (pull F).obj (tilde M) ⟶ tilde T :=
  ((SheafOfModules.pullbackPushforwardAdjunction (ringMap F)).homEquiv _ _).symm
    (toPush (S := S) M)

@[simp] theorem pullToTensor_transpose :
    (SheafOfModules.pullbackPushforwardAdjunction (ringMap F)).homEquiv _ _
      (pullToTensor (S := S) M) = toPush (S := S) M :=
  Equiv.apply_symm_apply _ _

end
end GLCAffineTildeBaseChangeMap
