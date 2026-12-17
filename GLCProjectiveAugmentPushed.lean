import GLCProjectiveAugmentGlobal
import GLCProjectiveAugmentCharts
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-! The actual ordinary pushed functions and signed forms in characteristic p admit this bounded acyclic resolution. Γ applied to it is the signed two-chart complex. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Augmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open TopologicalSpace Cohomology
open scoped ZeroObject
open AlgebraicGeometry TwoChart GLCSchemeModulePullback
open scoped Pushed
variable (k : Type u) [Field k]
local notation "Z" => model k
local notation "U₀" => Pushed.chart k Side.zero
local notation "U₁" => Pushed.chart k Side.infinity

variable (p : ℕ) [NeZero p] [CharP k p]
local notation "D" => Cartier.Global.pushD k p
local notation "O" => underlying (Cartier.Global.term k p 1)
local notation "Ω" => underlying (Cartier.Global.term k p Polynomial.X)

/-- The input differential is the actual pushforward map, in degrees 0 and 1. -/
def pushed : CochainComplex (Ab (Z).carrier) ℤ :=
  window (ShortComplex.mk (abMap D) (0 : Ω ⟶ 0) Limits.comp_zero)

def resolved : CochainComplex (Ab (Z).carrier) ℤ := window (signed D)

def comparison : pushed k p ⟶ resolved k p :=
  augmentation U₀ U₁ (abMap D)

omit [CharP k p] [NeZero p] in
theorem rows_exact :
    (row U₀ U₁ O).ShortExact ∧ (row U₀ U₁ Ω).ShortExact :=
  ⟨row_exact _ (covers k), row_exact _ (covers k)⟩

omit [NeZero p] in
theorem comparison_quasiIso : QuasiIso (comparison k p) :=
  quasiIso U₀ U₁ (abMap D) (covers k)

omit [NeZero p] in
theorem resolved_bounded (i : ℤ) (hi : i < 0 ∨ 2 < i) :
    IsZero ((resolved k p).X i) := bounded U₀ U₁ (abMap D) i hi

theorem resolved_acyclic (i : ℤ) :
    Acyclic ((resolved k p).X i) := by
  letI := noetherian k
  exact terms_acyclic U₀ U₁ (abMap D) (functions k p .zero) (functions k p .infinity)
    (forms k p .zero) (forms k p .infinity) i

/-- This is an isomorphism in the derived category of abelian sheaves, prior to Γ. -/
def derivedIso :
    letI := HasDerivedCategory.standard (Ab (Z).carrier)
    DerivedCategory.Q.obj (pushed k p) ≅ DerivedCategory.Q.obj (resolved k p) := by
  letI := HasDerivedCategory.standard (Ab (Z).carrier)
  letI := comparison_quasiIso k p
  exact asIso (DerivedCategory.Q.map (comparison k p))

/-- Evaluate the acyclic replacement at the terminal open. -/
def cechIso :
    ((sections (Z).carrier).mapHomologicalComplex (ComplexShape.up ℤ)).obj (resolved k p) ≅
      window ((Pushed.pushedTotal k p).map (forgetK k)) :=
  globalIso D

def deRhamIso :
    ((sections (Z).carrier).mapHomologicalComplex (ComplexShape.up ℤ)).obj (resolved k p) ≅
      window ((DeRham.total k).map (forgetK k)) :=
  evaluate (sections (Z).carrier) ((sectionIso D) ≪≫
    (forgetK k).mapShortComplex.mapIso (Pushed.comparison k p))

end
end GLC1.ProjectiveLine.Cartier.Augmentation
