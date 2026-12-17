import GLCProjectiveEffectiveOpen

/-! Glue two copies of Spec of the polynomial dual numbers by Laurent inversion fixing ε. The two actual affine restriction maps form a pullback. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Effective
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine Cartier.Direct
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "P" => (k[X] × k[X])
local notation "D" => DualNumber k[X]
local notation "L" => LaurentPolynomial k
local notation "B" => DualNumber L
local notation "A" => Spec (CommRingCat.of D)
local notation "W" => Spec (CommRingCat.of B)

local notation "j" i => Spec.map (CommRingCat.ofHom (res k i))

instance res_open (i : Side.{u}) : IsOpenImmersion (j i) := by
  cases i
  · exact first_open k
  · rw [← reversed]
    infer_instance

def glue : Scheme.GlueData.{u} := datum (j Side.zero) (flipIso k)
def space : Scheme.{u} := (glue k).glued
def chart (i : Side.{u}) : A ⟶ space k := (glue k).ι i
instance chart_open (i : Side.{u}) : IsOpenImmersion (chart k i) :=
  (glue k).ι_isOpenImmersion i

theorem covers (x : space k) : ∃ i : Side.{u}, ∃ y : A, (chart k i).base y = x :=
  (glue k).ι_jointly_surjective x

theorem square : IsPullback (j Side.zero) (j Side.infinity)
    (chart k Side.zero) (chart k Side.infinity) := by
  rw [← reversed]
  exact overlap _ _

def common : W ⟶ space k := (j Side.zero) ≫ chart k Side.zero

theorem route (i : Side.{u}) : (j i) ≫ chart k i = common k := by
  cases i
  · rfl
  · exact (square k).w.symm

end
end GLC1.ProjectiveLine.Effective
