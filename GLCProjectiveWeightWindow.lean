import GLCProjectiveWeightContract
import GLCProjectiveRigidWindow
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! Bundle the integral contraction as a homotopy equivalence of ℤ-indexed module cochain complexes. -/

namespace GLC1.ProjectiveLine.Weight
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

open Polynomial
open LaurentPolynomial (T invert)
variable (R : Type u) [CommRing R]
local notation "P" => (R[X] × R[X])
local notation "L" => LaurentPolynomial R

open CategoryTheory CategoryTheory.Limits

def total : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (ModuleCat.ofHom (d₀ R)) (ModuleCat.ofHom (d₁ R))
    (by apply ModuleCat.hom_ext; exact LinearMap.ext (complex R))

open scoped ZeroObject
open Cartier.Augmentation
local notation "V" => ModuleCat.of R R
abbrev nullModule : ModuleCat.{u} R := 0
local notation "Z" => nullModule R

def modes : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (0 : V ⟶ Z) (0 : Z ⟶ V) Limits.zero_comp

def projection : total R ⟶ modes R where
  τ₁ := ModuleCat.ofHom (anchor R)
  τ₂ := 0
  τ₃ := ModuleCat.ofHom (res R)
  comm₁₂ := Limits.comp_zero.trans Limits.comp_zero.symm
  comm₂₃ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun s => (trace_boundary R s).symm

def inclusion : modes R ⟶ total R where
  τ₁ := ModuleCat.ofHom (diagonal R)
  τ₂ := 0
  τ₃ := ModuleCat.ofHom (pole R)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (diagonal_closed R)
  comm₂₃ := Limits.zero_comp.trans Limits.zero_comp.symm

theorem section_retract : inclusion R ≫ projection R = 𝟙 (modes R) := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    exact LinearMap.ext (anchor_diagonal R)
  · exact (isZero_zero _).eq_of_src _ _
  · apply ModuleCat.hom_ext
    exact LinearMap.ext (res_pole R)

def full : HomotopyEquiv (window (total R)) (window (modes R)) := by
  refine Rigid.equivalence (projection R) (inclusion R) (section_retract R)
    (Rigid.contraction _ _ (ModuleCat.ofHom (h₁ R)) (ModuleCat.ofHom (h₂ R)) ?_ ?_ ?_)
  · apply ModuleCat.hom_ext
    exact LinearMap.ext (level₀ R)
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (s : Middle R)
    change s = h₂ R (d₁ R s) + d₀ R (h₁ R s) + 0
    rw [add_zero]
    exact level₁ R s
  · apply ModuleCat.hom_ext
    exact LinearMap.ext (level₂ R)


theorem quasi : QuasiIso (chain (inclusion R)) := by
  change QuasiIso (full R).inv
  infer_instance

end
end GLC1.ProjectiveLine.Weight
