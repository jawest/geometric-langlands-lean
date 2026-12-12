import GLC1Torus
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.Ring.Limits

/-!
# The torus zero-fiber test on a trivializing cover

Arinkin–Gaitsgory (arXiv:1201.6343v4), §§11.1.1–11.1.2, test a given
horizontal section in local trivializations using the Chevalley map.
For a split torus the local test detects zero. Here we descend that
vanishing along a covering family on a ringed site, the sheaf step in
Gaitsgory–Raskin, GLC I (arXiv:2405.03599v3), §1.5.4.

The inputs are a sheaf of modules, a section, and linear coordinates on
each member of the cover. Constructing them from a local system and
identifying the singularity stack remain geometric inputs.
-/

set_option warningAsError true

open CategoryTheory Opposite MvPolynomial

namespace GLC1.Torus

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  {X : C} {I : Type*} {U : I → C}

/-- A section vanishes exactly when its restrictions to a covering family vanish. -/
theorem restrictions_zero_iff {R : Sheaf J RingCat.{u}} (M : SheafOfModules.{u} R)
    (f : ∀ i, U i ⟶ X) (hf : Sieve.ofArrows U f ∈ J X) (A : M.val.obj (op X)) :
    (∀ i, M.val.map (f i).op A = 0) ↔ A = 0 := by
  constructor
  · intro h
    apply M.isSheaf.isSeparated X _ hf A 0
    intro Y g hg
    obtain ⟨i, a, rfl⟩ := Sieve.ofArrows.exists hg
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    have hi : M.val.presheaf.map (f i).op A = 0 := h i
    simp only [hi, map_zero]
  · rintro rfl i
    exact map_zero _

variable {ι : Type*} [DecidableEq ι] {S : Type u} [CommRing S]

/-- The invariant-polynomial test from `chevalley_eq_zero_iff` in local coordinates. -/
def InChevalleyZeroFiber (k : Type u) [CommRing k] [Algebra k S] (B : (ι → S) →ₗ[S] S) : Prop :=
  ∀ p : MvPolynomial ι k, IsInvariant p →
    aeval (fun j => B (Pi.single j 1)) p = aeval (0 : ι → S) p

variable [Finite ι] (k : Type u) [CommRing k] (O : Sheaf J CommRingCat.{u})
  [∀ V, Algebra k (O.val.obj V)]
  (M : SheafOfModules.{u} ((sheafCompose J (forget₂ CommRingCat RingCat)).obj O))

local notation "Γ" Y => O.val.obj (op Y)

/-- Test a section in one linear trivialization on each member of a cover.
The charts need no overlap condition since the section already exists. -/
theorem chevalley_on_cover_iff (f : ∀ i, U i ⟶ X) (hf : Sieve.ofArrows U f ∈ J X)
    (e : ∀ i, M.val.obj (op (U i)) ≃ₗ[Γ (U i)] ((ι → Γ (U i)) →ₗ[Γ (U i)] Γ (U i)))
    (A : M.val.obj (op X)) :
    (∀ i, InChevalleyZeroFiber k (e i (M.val.map (f i).op A))) ↔ A = 0 := by
  rw [← restrictions_zero_iff M f hf A]
  apply forall_congr'
  intro i
  exact (chevalley_eq_zero_iff k _).trans (e i).map_eq_zero_iff

/-- Passing the test on one cover implies it in every trivialization,
including on any further restriction. -/
theorem chevalley_on_cover_iff_all (f : ∀ i, U i ⟶ X) (hf : Sieve.ofArrows U f ∈ J X)
    (e : ∀ i, M.val.obj (op (U i)) ≃ₗ[Γ (U i)] ((ι → Γ (U i)) →ₗ[Γ (U i)] Γ (U i)))
    (A : M.val.obj (op X)) :
    (∀ i, InChevalleyZeroFiber k (e i (M.val.map (f i).op A))) ↔
      ∀ (Y : C) (g : Y ⟶ X) (d : M.val.obj (op Y) ≃ₗ[Γ Y] ((ι → Γ Y) →ₗ[Γ Y] Γ Y)),
        InChevalleyZeroFiber k (d (M.val.map g.op A)) := by
  constructor
  · intro h Y g d
    apply (chevalley_eq_zero_iff k _).mpr
    rw [(chevalley_on_cover_iff k O M f hf e A).mp h, map_zero, map_zero]
  · exact fun h i => h (U i) (f i) (e i)

end GLC1.Torus
