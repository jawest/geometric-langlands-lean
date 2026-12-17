import GLCProjectiveRigidBased

/-! Evaluation is split by constant sections. Its strict kernel implements the based complex. -/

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

def point : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (0 : V ⟶ Z) (0 : Z ⟶ Z) Limits.zero_comp

def evaluation : total k ⟶ point k where
  τ₁ := ModuleCat.ofHom (atZero k)
  τ₂ := 0
  τ₃ := 0
  comm₁₂ := Limits.comp_zero.trans Limits.comp_zero.symm
  comm₂₃ := Limits.zero_comp.trans Limits.comp_zero.symm

def constants : point k ⟶ total k where
  τ₁ := ModuleCat.ofHom (diagonal k)
  τ₂ := 0
  τ₃ := 0
  comm₁₂ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (diagonal_closed k)
  comm₂₃ := Limits.zero_comp.trans Limits.zero_comp.symm

theorem evaluation_split : constants k ≫ evaluation k = 𝟙 (point k) := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    exact LinearMap.ext (augment k)
  · exact (isZero_zero _).eq_of_src _ _
  · exact (isZero_zero _).eq_of_src _ _

def forgetFrame : based k ⟶ total k where
  τ₁ := ModuleCat.ofHom (Based k).subtype
  τ₂ := 𝟙 _
  τ₃ := 𝟙 _
  comm₁₂ := by rw [Category.comp_id]; rfl
  comm₂₃ := by rw [Category.comp_id, Category.id_comp]; rfl

theorem evaluation_zero : forgetFrame k ≫ evaluation k = 0 := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    exact LinearMap.ext fun s => LinearMap.mem_ker.mp s.property
  · exact (isZero_zero _).eq_of_tgt _ _
  · exact (isZero_zero _).eq_of_tgt _ _

def liftBased {S : ShortComplex (ModuleCat.{u} k)} (f : S ⟶ total k)
    (hf : f ≫ evaluation k = 0) : S ⟶ based k where
  τ₁ := ModuleCat.ofHom (LinearMap.codRestrict (Based k) f.τ₁.hom fun s =>
    LinearMap.mem_ker.mpr (congrArg (fun g => g.τ₁.hom s) hf))
  τ₂ := f.τ₂
  τ₃ := f.τ₃
  comm₁₂ := f.comm₁₂
  comm₂₃ := f.comm₂₃

def kernelLimit : IsLimit (KernelFork.ofι (forgetFrame k) (evaluation_zero k)) := by
  refine KernelFork.IsLimit.ofι _ _ (fun f hf => liftBased k f hf) ?_ ?_
  · intro S f hf
    apply ShortComplex.hom_ext
    · rfl
    · exact Category.comp_id _
    · exact Category.comp_id _
  · intro S f hf g e
    subst f
    apply ShortComplex.hom_ext
    · apply ModuleCat.hom_ext
      exact LinearMap.ext fun _ => Subtype.ext rfl
    · exact (Category.comp_id _).symm
    · exact (Category.comp_id _).symm

end
end GLC1.ProjectiveLine.Rigid
