import GLCProjectiveRigidLineConstants
import GLCProjectiveRigidLineHorizontal

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.RigidLine
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective Cartier.Direct
variable {k : Type u} [Field k]
local notation:max "𝒪" X:max => SheafOfModules.unit (Scheme.ringCatSheaf X)

/-! Actual horizontal pairs, including the map on forms. The fixed-frame statement quantifies over all origin frames with the required reduction. -/
local notation "K" => DualNumber k
local notation "A" => DualNumber k[X]
local notation "Z" => space k
local notation:max "B" R:max => Spec (CommRingCat.of R)
local notation "Y₀" => model k
local notation "ι₀" => AFrame.inclusion k
variable {S : (space k).Modules}

open Cohomology
open KUniversal (omega base)
variable {F : (space k).Modules}
    (d : underlying S ⟶ underlying F) (hd : KLine.Connection (KUniversal.differential k) d)
local notation "Ω₀" => omega k


/-- Actual horizontal trivializations with a prescribed special fibre. -/
abbrev Frames (τ : (pull ι₀).obj S ≅ 𝒪 Y₀) :=
  { a : (S ≅ 𝒪 Z) × (F ≅ Ω₀) // restrict ι₀ a.1 = τ ∧ Horizontal d a.1 a.2 }

variable (L : AFrame.LocallyLine S) (τ : (pull (AFrame.inclusion k)).obj S ≅ SheafOfModules.unit (model k).ringCatSheaf)
include hd

theorem determined {a b : Frames d τ} (h : a.val.1 = b.val.1) : a = b := by
  apply Subtype.ext
  apply Prod.ext h
  have t := a.property.2
  rw [h] at t
  exact (complete d hd b.val.1).unique t b.property.2

include L in
theorem unframed : Nonempty (Frames d τ) := by
  obtain ⟨e⟩ := free d hd L τ
  obtain ⟨o,ho⟩ := compatible_exists e τ
  obtain ⟨f,⟨hf,_⟩,_⟩ := prescribed e τ o ho
  obtain ⟨c,hc,_⟩ := complete d hd f
  exact ⟨⟨(f,c),hf,hc⟩⟩

include L in
theorem rigid (o : (pull (origin k)).obj S ≅ 𝒪 (B K)) :
    (∃! a : Frames d τ, restrict (origin k) a.val.1 = o) ↔ Compatible τ o := by
  constructor
  · rintro ⟨a,rfl,_⟩
    exact (compatible_iff a.val.1 τ).mpr a.property.1
  intro h
  obtain ⟨e⟩ := free d hd L τ
  obtain ⟨f,⟨hf,fo⟩,uniq⟩ := prescribed e τ o h
  obtain ⟨c,hc,_⟩ := complete d hd f
  exact ⟨⟨(f,c),hf,hc⟩,fo,fun b hb => determined d hd τ (uniq _ ⟨b.property.1,hb⟩)⟩

def translate (a : Frames d τ) (c : k) : Frames d τ :=
  let e := a.val.1 ≪≫ shift c
  let h := (complete d hd e).exists
  ⟨(e,h.choose),(shifted _ c).trans a.property.1,h.choose_spec⟩

theorem translate_zero (a : Frames d τ) : translate d hd τ a 0 = a := by
  apply determined d hd τ
  symm
  apply (ratio_eq _ _).mp
  change ratioOf a.val.1 (a.val.1 ≪≫ scalar (constant (step (0 : k)))) = 1
  rw [ratio_post,step_zero]
  simp [constant]

theorem translate_origin (a : Frames d τ) (c : k) :
    (ratioOf (restrict (origin k) a.val.1)
      (restrict (origin k) (translate d hd τ a c).val.1)).val =
    StructureSheaf.toOpen K ⊤ (1 + tiny c) := by
  rw [ratio_restrict]
  change (origin k).appTop (ratioOf a.val.1 (a.val.1 ≪≫ scalar (constant (step c)))).val = _
  rw [ratio_post,eval_constant,step_formula]

theorem translate_add (a : Frames d τ) (b c : k) :
    translate d hd τ a (b+c) = translate d hd τ (translate d hd τ a b) c := by
  apply determined d hd τ
  change a.val.1 ≪≫ shift (b+c) = (a.val.1 ≪≫ shift b) ≪≫ shift c
  rw [shift_add, Iso.trans_assoc]

theorem torsor (a b : Frames d τ) : ∃! c : k, b = translate d hd τ a c := by
  obtain ⟨c,hc,uniq⟩ := ambiguity a.val.1 b.val.1 (a.property.1.trans b.property.1.symm)
  refine ⟨c,determined d hd τ hc,fun r hr => uniq r ?_⟩
  exact congrArg (fun z : Frames d τ => z.val.1) hr

end
end GLC1.ProjectiveLine.RigidLine
