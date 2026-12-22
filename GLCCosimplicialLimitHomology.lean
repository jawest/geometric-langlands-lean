import GLCCosimplicialLimit
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! The ordinary cosimplicial limit is the zeroth homology of the actual alternating row. -/
open CategoryTheory CategoryTheory.Limits Simplicial
namespace GLCCosimplicialLimit
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (X : CosimplicialObject C)
local notation "K" => AlgebraicTopology.AlternatingCofaceMapComplex.obj X

/-- The actual signed row starts with the difference of the two cofaces. -/
theorem alternating_zero : (K).d 0 1 = d₀ X - d₁ X := by
  change (AlgebraicTopology.AlternatingCofaceMapComplex.obj X).d 0 (0+1) = _
  unfold AlgebraicTopology.AlternatingCofaceMapComplex.obj
  rw [CochainComplex.of_d]
  simp [AlgebraicTopology.AlternatingCofaceMapComplex.objD, Fin.sum_univ_two,
    CosimplicialObject.δ, sub_eq_add_neg]

/-- The first coface equalizer is the cycles object of the alternating row in degree zero. -/
def alternatingKernel [HasEqualizer (d₀ X) (d₁ X)] :
    KernelFork ((K).sc' 0 0 1).g :=
  KernelFork.ofι (equalizer.ι (d₀ X) (d₁ X)) (by
    change _ ≫ (K).d 0 1 = 0
    rw [alternating_zero, Preadditive.comp_sub, equalizer.condition, sub_self])

def alternatingKernelIsLimit [HasEqualizer (d₀ X) (d₁ X)] :
    IsLimit (alternatingKernel X) := by
  refine Fork.IsLimit.mk' _ (fun s => ?_)
  have h := s.condition
  change s.ι ≫ (K).d 0 1 = s.ι ≫ 0 at h
  rw [alternating_zero, Preadditive.comp_sub, comp_zero, sub_eq_zero] at h
  refine ⟨equalizer.lift s.ι h, equalizer.lift_ι _ _, fun {f} hf => ?_⟩
  apply (cancel_mono (equalizer.ι (d₀ X) (d₁ X))).mp
  rw [equalizer.lift_ι]
  exact hf

/-- There is no boundary entering degree zero, so homology is the ordinary equalizer. -/
def homologyZeroIsoEqualizer [CategoryWithHomology C] [HasEqualizer (d₀ X) (d₁ X)] :
    (K).homology 0 ≅ equalizer (d₀ X) (d₁ X) :=
  (K).homologyIsoSc' 0 0 1 (by simp) (by simp) ≪≫
    (ShortComplex.LeftHomologyData.ofIsLimitKernelFork ((K).sc' 0 0 1)
      (show (K).d 0 0 = 0 from (K).shape 0 0 (by simp))
      (alternatingKernel X) (alternatingKernelIsLimit X)).homologyIso

/-- Actual Mathlib limit versus actual Mathlib homology, with no chosen strict cone. -/
def limitIsoHomologyZero [CategoryWithHomology C] [HasEqualizer (d₀ X) (d₁ X)] [HasLimit X] :
    limit X ≅ (K).homology 0 :=
  limitIsoEqualizer X ≪≫ (homologyZeroIsoEqualizer X).symm

end
end GLCCosimplicialLimit
