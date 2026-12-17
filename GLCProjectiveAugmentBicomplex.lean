import GLCProjectiveAugmentPushed

/-! Form degree first. The inner augmented rows occupy degrees 0 (input), 1 (charts), 2 (overlap). -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Augmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open TopologicalSpace Cohomology
open scoped ZeroObject
variable {C : Type*} [Category C] [Abelian C]

variable {R S : ShortComplex C} (r : R ⟶ S)

def doubleRows : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  window (ShortComplex.mk (chain r) (0 : _ ⟶ (0 : CochainComplex C ℤ)) Limits.comp_zero)

theorem vertical : (doubleRows r).d 0 1 = chain r :=
  CochainComplex.of_d _ _ (square (ShortComplex.mk (chain r)
    (0 : _ ⟶ (0 : CochainComplex C ℤ)) Limits.comp_zero)) 0

theorem double_exact (h : R.ShortExact) (e : S.ShortExact) (j i : ℤ) :
    ((doubleRows r).X j).ExactAt i := by
  match j with
  | .ofNat 0 => exact short_acyclic h i
  | .ofNat 1 => exact short_acyclic e i
  | .ofNat 2 | .ofNat (_+3) | .negSucc _ =>
    apply ShortComplex.exact_of_isZero_X₂
    exact (HomologicalComplex.eval C (ComplexShape.up ℤ) i).map_isZero
      (isZero_zero (CochainComplex C ℤ))

open AlgebraicGeometry TwoChart GLCSchemeModulePullback
open scoped Pushed
variable (k : Type u) [Field k]
local notation "Z" => model k
local notation "U₀" => Pushed.chart k Side.zero
local notation "U₁" => Pushed.chart k Side.infinity

variable (p : ℕ) [CharP k p]
local notation "D" => Cartier.Global.pushD k p

def bicomplex := doubleRows (C := Ab (Z).carrier)
  (R := row U₀ U₁ (underlying (Cartier.Global.term k p 1)))
  (S := row U₀ U₁ (underlying (Cartier.Global.term k p Polynomial.X))) (data D)

theorem exact_rows (j i : ℤ) : ((bicomplex k p).X j).ExactAt i :=
  double_exact (rows U₀ U₁ (abMap D)) (rows_exact k p).1 (rows_exact k p).2 j i

end
end GLC1.ProjectiveLine.Cartier.Augmentation
