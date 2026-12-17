import GLCProjectiveRigidContract
import GLCProjectiveRigidWindow

/-! Retraction of the signed Čech–de Rham complex onto constants in degree zero and residues in degree two. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Rigid
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open Polynomial TwoChart DeRham Cech Sections
variable (k : Type u) [Field k]
local notation "δ₀" => sectionDifference k 0
local notation "δ₁" => sectionDifference k (-2)
open scoped ZeroObject
open Cartier.Augmentation
local notation "V" => ModuleCat.of k k
abbrev nullModule : ModuleCat.{u} k := 0
local notation "Z" => nullModule k

def modes : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (0 : V ⟶ Z) (0 : Z ⟶ V) Limits.zero_comp

def project : total k ⟶ modes k where
  τ₁ := ModuleCat.ofHom (atZero k)
  τ₂ := 0
  τ₃ := ModuleCat.ofHom (residue k)
  comm₁₂ := Limits.comp_zero.trans Limits.comp_zero.symm
  comm₂₃ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun s => (trace_boundary k s).symm

def includeModes : modes k ⟶ total k where
  τ₁ := ModuleCat.ofHom (diagonal k)
  τ₂ := 0
  τ₃ := ModuleCat.ofHom (pole k)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (diagonal_closed k)
  comm₂₃ := Limits.zero_comp.trans Limits.zero_comp.symm

theorem section_retract : includeModes k ≫ project k = 𝟙 (modes k) := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    exact LinearMap.ext (augment k)
  · exact (isZero_zero _).eq_of_src _ _
  · apply ModuleCat.hom_ext
    exact LinearMap.ext (trace_pole k)

def full : HomotopyEquiv (window (total k)) (window (modes k)) := by
  refine equivalence (project k) (includeModes k) (section_retract k)
    (contraction _ _ (ModuleCat.ofHom (hOne k)) (ModuleCat.ofHom (hTwo k)) ?_ ?_ ?_)
  · apply ModuleCat.hom_ext
    exact LinearMap.ext (level_zero k)
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (s : Middle k)
    change s = hTwo k (dOne k s) + dZero k (hOne k s) + 0
    rw [add_zero]
    exact level_one k s
  · apply ModuleCat.hom_ext
    exact LinearMap.ext (level_two k)

end
end GLC1.ProjectiveLine.Rigid
