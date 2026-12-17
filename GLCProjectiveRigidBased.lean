import GLCProjectiveRigidModel

/-! Rigidification at zero removes precisely the constant summand. -/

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
local notation "Z" => nullModule k

def based : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (ModuleCat.ofHom ((dZero k).comp (Based k).subtype))
    (ModuleCat.ofHom (dOne k))
    (by apply ModuleCat.hom_ext; exact LinearMap.ext fun s => dOne_dZero k s.val)

def topLine : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (0 : Z ⟶ Z) (0 : Z ⟶ V) Limits.zero_comp

def traceMap : based k ⟶ topLine k where
  τ₁ := 0
  τ₂ := 0
  τ₃ := ModuleCat.ofHom (residue k)
  comm₁₂ := Limits.zero_comp.trans Limits.comp_zero.symm
  comm₂₃ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun s => (trace_boundary k s).symm

def poleMap : topLine k ⟶ based k where
  τ₁ := 0
  τ₂ := 0
  τ₃ := ModuleCat.ofHom (pole k)
  comm₁₂ := Limits.zero_comp.trans Limits.zero_comp.symm
  comm₂₃ := Limits.zero_comp.trans Limits.zero_comp.symm

theorem pole_retract : poleMap k ≫ traceMap k = 𝟙 (topLine k) := by
  apply ShortComplex.hom_ext
  · exact (isZero_zero _).eq_of_src _ _
  · exact (isZero_zero _).eq_of_src _ _
  · apply ModuleCat.hom_ext
    exact LinearMap.ext (trace_pole k)

def basedOne : Middle k →ₗ[k] Based k :=
  (normalized k).symm.toLinearMap.comp (LinearMap.fst _ _ _)

def reduced : HomotopyEquiv (window (based k)) (window (topLine k)) := by
  refine equivalence (traceMap k) (poleMap k) (pole_retract k)
    (contraction _ _ (ModuleCat.ofHom (basedOne k)) (ModuleCat.ofHom (hTwo k)) ?_ ?_ ?_)
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (s : Based k)
    change s = (normalized k).symm (normalized k s) + 0
    rw [LinearEquiv.symm_apply_apply, add_zero]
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
