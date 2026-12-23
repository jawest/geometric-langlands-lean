import GLCFaceDegenerateBoundary
import GLCFaceResolution

open CategoryTheory
open scoped BigOperators
namespace GLCFaceNormalizedQuotient
open GLCSimplexFaces GLCFaceDegenerateQuotient GLCFaceFullRepresentable
open GLCFaceDegenerateBoundary GLCFaceResolution
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable (A : Type u) [CommRing A]

/-- The degreewise quotient by actual degeneracies intertwines the signed
boundaries on full and faces-only representable complexes. -/
def quotientChain (i : Faces) : fullChains A i ⟶ (chains A).obj i where
  f n := ModuleCat.ofHom (project A (level n) i)
  comm' x y h := by
    change y+1=x at h
    subst x
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro g a
    change ((chains A).obj i).d (y+1) y
      (project A (level (y+1)) i (Finsupp.single g a)) =
        project A (level y) i ((fullChains A i).d (y+1) y (Finsupp.single g a))
    by_cases hg : Mono g
    · let α : level (y+1) ⟶ i := ⟨g,hg⟩
      have hα := project_monic_single A (level (y+1)) i α a
      change project A (level (y+1)) i (Finsupp.single g a) = Finsupp.single α a at hα
      rw [hα, differential_single, full_d_single, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_zsmul]
      exact congrArg ((-1 : ℤ)^j.val • ·)
        (project_monic_single A (level y) i (face y j ≫ α) a).symm
    · rw [project_nonmonic_single A _ _ _ hg, map_zero]
      obtain ⟨j,g',rfl⟩ := (degenerate_iff y i g).mp hg
      exact (projected_degenerate_boundary A y i j g' a).symm

theorem quotient_surjective (i : Faces) (n : ℕ) :
    Function.Surjective ((quotientChain A i).f n) := by
  intro x
  exact ⟨inject A (level n) i x, DFunLike.congr_fun (project_split A (level n) i) x⟩

end
end GLCFaceNormalizedQuotient
