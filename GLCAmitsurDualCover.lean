import GLCAmitsurDualOne
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.Algebra.Module.LocalizedModule.Submodule

/-! From an actual cover by principal opens to finite presentation.
Localize the kernel of a global finite free presentation, then descend
finite generation of that kernel. -/
noncomputable section
universe u v
set_option warningAsError true
set_option autoImplicit false

namespace GLCAmitsurDual
set_option maxHeartbeats 750000

variable {A : Type u} [CommRing A] {M : Type v} {N : Type*}
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

theorem finite_relations (S : Submonoid A) [Module.Finite A M]
    [Module.FinitePresentation (Localization S) (LocalizedModule S N)]
    (f : M →ₗ[A] N) (hf : Function.Surjective f) :
    Module.Finite (Localization S) (LocalizedModule S (LinearMap.ker f)) := by
  have e : (LinearMap.ker f).localized S = LinearMap.ker (LocalizedModule.map S f) :=
    LinearMap.localized'_ker_eq_ker_localizedMap (Localization S) S
      (LocalizedModule.mkLinearMap S M) (LocalizedModule.mkLinearMap S N) f
  haveI : Module.Finite (Localization S) ((LinearMap.ker f).localized S) := by
    rw [e]
    exact Module.Finite.iff_fg.mpr (Module.FinitePresentation.fg_ker _
      (LocalizedModule.map_surjective S f hf))
  let u := Submodule.localizedEquiv S (LinearMap.ker f)
  exact Module.Finite.of_surjective u.toLinearMap u.surjective

theorem presented_on_cover (t : Set A) (ht : Ideal.span t = ⊤)
    (h : ∀ g : t, Module.FinitePresentation (Localization.Away g.val)
      (LocalizedModule (Submonoid.powers g.val) M)) :
    Module.FinitePresentation A M := by
  classical
  haveI : Module.Finite A M := Module.Finite.of_localizationSpan t ht fun g =>
    letI := h g
    inferInstance
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := A) (M := M)
  let f := Finsupp.linearCombination A (Subtype.val : s → M)
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    unfold f
    rw [Finsupp.range_linearCombination,Subtype.range_val]
    exact hs
  refine ⟨s,hs,Module.Finite.iff_fg.mp ?_⟩
  apply Module.Finite.of_localizationSpan t ht
  intro g
  letI := h g
  exact finite_relations (Submonoid.powers g.val) f hf

def FreeOn (t : Set A) (M : Type v) [AddCommGroup M] [Module A M] : Prop :=
  ∀ g : t, Module.Finite (Localization.Away g.val)
      (LocalizedModule (Submonoid.powers g.val) M) ∧
    Module.Free (Localization.Away g.val) (LocalizedModule (Submonoid.powers g.val) M)

theorem presented_of_free (t : Set A) (ht : Ideal.span t = ⊤) (h : FreeOn t M) :
    Module.FinitePresentation A M := by
  apply presented_on_cover t ht
  intro g
  letI := (h g).1
  letI := (h g).2
  exact Module.finitePresentation_of_projective _ _

theorem local_unit_ideal {B : Type v} [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] (t : Set A) (ht : Ideal.span t = ⊤) (h : FreeOn t B) :
    LinearMap.range (evaluate A (1 : B)) = ⊤ := by
  letI := presented_of_free t ht h
  letI : Module.Projective A B := Module.Flat.projective_of_finitePresentation
  exact unit_ideal A B

end GLCAmitsurDual
