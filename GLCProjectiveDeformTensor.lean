import GLCProjectiveDeformWindow
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.Algebra.Homology.BifunctorShift

/-! Coefficient complexes and the two shifts of the coefficient line. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Linearized
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open TwoChart Sections Cech DeRham
variable (k : Type u) [Field k]

open CategoryTheory.MonoidalCategory
variable {R : Type u} [CommRing R]

local instance : (curriedTensor (ModuleCat.{u} R)).Additive where
  map_add := by
    intro A B f g
    apply NatTrans.ext
    funext Z
    exact MonoidalPreadditive.add_whiskerRight f g

local instance (A : ModuleCat.{u} R) :
    ((curriedTensor (ModuleCat R)).obj A).Additive :=
  inferInstanceAs (tensorLeft A).Additive

abbrev modules := ModuleCat.{u} k
local notation "V" => modules k
local instance (A : ModuleCat.{u} R) :
    PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
      ((curriedTensor (ModuleCat R)).flip.obj A) :=
  Functor.preservesInitialObject_of_preservesZeroMorphisms (tensorRight A)

local notation "K" => CochainComplex V ℤ
local notation "U" => HomologicalComplex.tensorUnit V (ComplexShape.up ℤ)
local notation "F" => curriedTensor V

/-- The underlying cochain complex of the square-zero ideal is the first factor.
All terms involving two ideal elements vanish in the linearized problem. -/
abbrev withIdeal (I : K) := HomologicalComplex.tensorObj I (tangent k)

def tensorComparison (I : K) : withIdeal k I ≅
    (HomologicalComplex.tensorObj I (Cartier.Augmentation.window (DeRham.total k)))⟦(1 : ℤ)⟧ :=
  HomologicalComplex₂.total.mapIso
    ((((F).mapBifunctorHomologicalComplex _ _).obj I).mapIso (comparison k)) (ComplexShape.up ℤ) ≪≫
    CochainComplex.mapBifunctorShift₂Iso I (Cartier.Augmentation.window (DeRham.total k)) F 1

/-- A single copy of k in degree m, with zero differential. -/
abbrev line (m : ℤ) := U⟦-m⟧
abbrev withLine (m : ℤ) := withIdeal k (line k m)

def lineIso (m : ℤ) : withLine k m ≅ (raw k)⟦(1-m : ℤ)⟧ :=
  CochainComplex.mapBifunctorShift₁Iso U (tangent k) F (-m) ≪≫
    (CategoryTheory.shiftFunctor _ (-m)).mapIso (HomologicalComplex.leftUnitor (tangent k)) ≪≫
    ((shiftFunctorAdd' _ 1 (-m) (1-m) (by omega)).app (raw k)).symm

end
end GLC1.ProjectiveLine.Linearized
