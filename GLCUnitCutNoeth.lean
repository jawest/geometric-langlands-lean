import GLCUnitCut
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Noetherian.Orzech

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

namespace UnitCutNoeth

section
variable {C : Type*} [Category C] [Preadditive C] {A : C}

/-- Precomposition with the section is surjective, hence injective.
This argument does not apply to a bare injective endomorphism. -/
theorem split_probe (R : Type*) [CommRing R] [Linear R C]
    (b s : A ⟶ A) (hs : s ≫ b = 𝟙 A) (Z : C) [IsNoetherian R (A ⟶ Z)] :
    Function.Surjective (fun f : A ⟶ Z => b ≫ f) := by
  have hj : Function.Injective (Linear.leftComp R Z s) := by
    apply IsNoetherian.injective_of_surjective_endomorphism
    intro f
    exact ⟨b ≫ f, by change s ≫ b ≫ f = f; rw [← Category.assoc, hs, Category.id_comp]⟩
  intro f
  refine ⟨s ≫ f, hj ?_⟩
  change s ≫ b ≫ s ≫ f = s ≫ f
  rw [← Category.assoc, hs, Category.id_comp]

end

section
variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

theorem fibre (R : Type*) [CommRing R] [Linear R C] {U A : C} (g : UnitCut.Generated U A)
    (fin : ∀ n : ℤ, IsNoetherian R (A ⟶ U⟦n⟧)) (b : A ⟶ A) [Epi b] : IsIso b := by
  obtain ⟨K, i, d, ht⟩ := distinguished_cocone_triangle₁ b
  have : Mono i := Triangle.mono₁ _ ht (Triangle.mor₃_eq_zero_of_epi₂ _ ht (inferInstanceAs (Epi b)))
  have := isSplitMono_of_mono i
  have hk : UnitCut.Generated U K := fun P u z r s t =>
    r K A i (retraction i) (IsSplitMono.id i) (g P u z r s t)
  refine UnitCut.triangleTest U b i d ht (fun n => ?_) (UnitCut.detect hk)
  have := fin n
  have := isSplitEpi_of_epi b
  exact split_probe R b (section_ b) (IsSplitEpi.id b) (U⟦n⟧)

/-- No modules on Hom in B and no colimit hypothesis on G. -/
theorem viaFibre {B D' : Type*} [Category B] [Category D'] {X : B}
    {e : B ⥤ D'} {c : D' ⥤ B} (a : e ⊣ c)
    (h : Nonempty ((e ⋙ c) ⋙ coyoneda.obj (op X) ≅ coyoneda.obj (op X)))
    {V : B ⥤ C} {G : C ⥤ B} (p : V ⊣ G) (R : Type*) [CommRing R] [Linear R C]
    {U : C} (g : UnitCut.Generated U (V.obj X))
    (fin : ∀ n : ℤ, IsNoetherian R (V.obj X ⟶ U⟦n⟧)) (M : C) :
    Function.Bijective (e.map : (X ⟶ G.obj M) → _) := by
  obtain ⟨w, hw, eq⟩ := UnitCut.extract a h
  have : Epi (V.map w) := ⟨fun {Y} f f' he => (p.homEquiv _ _).injective
    ((cancel_epi w).mp (by rw [← p.homEquiv_naturality_left,
      ← p.homEquiv_naturality_left, he]))⟩
  have := fibre R g fin (V.map w)
  exact (eq _).2 (UnitCut.point p w M)
end

/-- The Artinian argument cannot simply be invoked with Noetherianity. -/
theorem bare_injection_control :
    IsNoetherian ℤ ℤ ∧ Function.Injective (fun n : ℤ => 2*n) ∧
      ¬ Function.Surjective (fun n : ℤ => 2*n) := by
  refine ⟨inferInstance, fun a b h => ?_, fun h => ?_⟩
  · change 2*a = 2*b at h
    omega
  · obtain ⟨n,hn⟩ := h 1
    change 2*n = 1 at hn
    omega


end UnitCutNoeth
