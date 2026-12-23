import GLCFaceRepresentable
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Isomorphisms

open CategoryTheory
namespace GLCFaceDegenerateQuotient
open GLCSimplexFaces
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable (A : Type u) [CommRing A]

abbrev monoSet (p i : Faces) : Set (p.obj ⟶ i.obj) := fun α => Mono α

def degenerate (p i : Faces) : Submodule A ((p.obj ⟶ i.obj) →₀ A) :=
  Finsupp.supported A A (monoSet p i)ᶜ

def project (p i : Faces) : ((p.obj ⟶ i.obj) →₀ A) →ₗ[A] ((p ⟶ i) →₀ A) :=
  Finsupp.lsubtypeDomain (monoSet p i)

def inject (p i : Faces) : ((p ⟶ i) →₀ A) →ₗ[A] ((p.obj ⟶ i.obj) →₀ A) :=
  Finsupp.lmapDomain A A Subtype.val

theorem project_split (p i : Faces) :
    (project A p i).comp (inject A p i) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro g a
  change Finsupp.subtypeDomain (fun x => x ∈ monoSet p i)
    (Finsupp.mapDomain Subtype.val (Finsupp.single g a)) = Finsupp.single g a
  rw [Finsupp.mapDomain_single]
  ext α
  change (Finsupp.single g.1 a) α.1 = (Finsupp.single g a) α
  by_cases h : α=g
  · subst α
    simp
  · have hv : α.1 ≠ g.1 := fun hh => h (Subtype.ext hh)
    rw [Finsupp.single_eq_of_ne (Ne.symm hv)]
    exact (Finsupp.single_eq_of_ne (Ne.symm h)).symm

theorem ker_project (p i : Faces) : LinearMap.ker (project A p i) = degenerate A p i := by
  ext x
  rw [LinearMap.mem_ker, degenerate, Finsupp.mem_supported']
  constructor
  · intro hx f hf
    have hm : Mono f := by simpa only [Set.mem_compl_iff, monoSet, not_not] using hf
    exact DFunLike.congr_fun hx (⟨f,hm⟩ : p ⟶ i)
  · intro hx
    ext f
    exact hx f.1 (by simpa only [Set.mem_compl_iff, monoSet, not_not] using f.2)

/-- Degreewise quotient of the full representable by degenerate generators. -/
def quotientEquiv (p i : Faces) :
    (((p.obj ⟶ i.obj) →₀ A) ⧸ degenerate A p i) ≃ₗ[A] ((p ⟶ i) →₀ A) := by
  rw [← ker_project]
  apply LinearMap.quotKerEquivOfSurjective
  intro y
  exact ⟨inject A p i y, DFunLike.congr_fun (project_split A p i) y⟩

theorem degenerate_iff (n : ℕ) (i : Faces) (f : SimplexCategory.mk (n+1) ⟶ i.obj) :
    ¬ Mono f ↔ ∃ (j : Fin (n+1)) (g : SimplexCategory.mk n ⟶ i.obj),
      f = SimplexCategory.σ j ≫ g := by
  constructor
  · intro hf
    exact SimplexCategory.eq_σ_comp_of_not_injective f
      (fun he => hf (SimplexCategory.mono_iff_injective.mpr he))
  · rintro ⟨j,g,rfl⟩ h
    letI := h
    have hm : Mono (SimplexCategory.σ j) := mono_of_mono_fac (show SimplexCategory.σ j ≫ g = _ from rfl)
    have hlen := SimplexCategory.le_of_mono (f := SimplexCategory.σ j) hm
    omega

def degeneracyMap (n : ℕ) (i : Faces) (j : Fin (n+1)) :
    ((SimplexCategory.mk n ⟶ i.obj) →₀ A) →ₗ[A]
      ((SimplexCategory.mk (n+1) ⟶ i.obj) →₀ A) :=
  Finsupp.lmapDomain A A (fun g => SimplexCategory.σ j ≫ g)

theorem degenerate_eq_ranges (n : ℕ) (i : Faces) :
    degenerate A (level (n+1)) i =
      ⨆ j : Fin (n+1), LinearMap.range (degeneracyMap A n i j) := by
  apply le_antisymm
  · rw [degenerate, Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    have h : ¬Mono f := hf
    obtain ⟨j,g,rfl⟩ := (degenerate_iff n i f).mp h
    apply (le_iSup (fun j => LinearMap.range (degeneracyMap A n i j)) j)
    exact ⟨Finsupp.single g 1, Finsupp.mapDomain_single⟩
  · apply iSup_le
    intro j x hx
    obtain ⟨f,rfl⟩ := hx
    induction f using Finsupp.induction with
    | zero => simp
    | single_add g a f _ _ ih =>
      rw [map_add]
      apply Submodule.add_mem _ _ ih
      change Finsupp.mapDomain (fun g => SimplexCategory.σ j ≫ g) (Finsupp.single g a) ∈ _
      rw [Finsupp.mapDomain_single]
      exact Finsupp.single_mem_supported A a ((degenerate_iff n i _).mpr ⟨j,g,rfl⟩)

end
end GLCFaceDegenerateQuotient
