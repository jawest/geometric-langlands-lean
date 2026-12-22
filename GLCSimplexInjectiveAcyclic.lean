import GLCSimplexCofreeEffacement
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! The alternating-coface cohomology of injective cosimplicial modules
vanishes in positive degrees, by retracting the checked effacement. -/
open CategoryTheory CategoryTheory.Limits Simplicial
namespace GLCSimplexCofreeCochains
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
variable {A : Type u} [CommRing A]

theorem injective_exact_succ (X : CosimplicialObject (ModuleCat.{u} A)) [Injective X]
    (p : ℕ) : (AlgebraicTopology.AlternatingCofaceMapComplex.obj X).ExactAt (p+1) := by
  let F := AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{u} A)
  let Y := family (fun Δ => X.obj Δ)
  let i : X ⟶ Y := efface X
  letI : Mono i := efface_mono X
  let r : Y ⟶ X := Injective.factorThru (𝟙 X) i
  have hir : i ≫ r = 𝟙 X := Injective.comp_factorThru (𝟙 X) i
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℕ) (p+1)
  have hz : IsZero (H.obj (F.obj Y)) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (family_exact_succ (fun Δ => X.obj Δ) p)
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine hz.of_iso ⟨H.map (F.map i), H.map (F.map r), ?_, hz.eq_of_src _ _⟩
  rw [← H.map_comp, ← F.map_comp, hir, F.map_id]
  exact H.map_id (F.obj X)

end
end GLCSimplexCofreeCochains
