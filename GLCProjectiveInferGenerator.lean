import GLCProjectiveKLineRealize

open CategoryTheory Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Infer
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective Cartier.Direct
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)

open KUniversal Cohomology
open GLCAffineCartier.Forms (Bilinear IsTensor)
open GLCAffineCartier.Signed (onSecond)
open GLCAffineCartier.Recovery (tensor_second)
section
variable {Z : Scheme.{u}} {T M N F : Z.Modules}
    {B : Bilinear T M N} {C : Bilinear T M F}

theorem tensor_change (hb : IsTensor B) (hc : IsTensor C) :
    ∃ e : N ≅ F, ∀ U w x, e.hom.val.app (op U) (B.app U w x) = C.app U w x := by
  obtain ⟨f,hf,_⟩ := hb F C
  obtain ⟨g,hg,_⟩ := hc N B
  refine ⟨⟨f,g,?_,?_⟩,hf⟩
  · apply (hb N B).unique _ (fun _ _ _ => rfl)
    intro U w x
    exact (congrArg (g.val.app (op U)) (hf U w x)).trans (hg U w x)
  · apply (hc F C).unique _ (fun _ _ _ => rfl)
    intro U w x
    exact (congrArg (f.val.app (op U)) (hg U w x)).trans (hf U w x)
end

local notation "r" => Effective.boundary k (lineUnit (base k))
local notation "Z" => space k

theorem spans (U : (Z).Opens) (hu : (KUniversal.atlas k).small U)
    (m : Sec (sectionsLine (base k)) U) :
    ∃ a : Γ(Z,U), m = a • unitSection k U := by
  obtain ⟨i,hi⟩ := hu
  let V := chart k i ⁻¹ᵁ U
  let e := ringChart i U hi
  let a := e.symm (extract V ((pr r i).val.app (op U) m))
  refine ⟨a,?_⟩
  apply (Effective.bij (chart k) (opening k) (common k) (route k) (Effective.square k)
    (toCommon k (lineUnit (base k))) i U hi).1
  have h : (pr r i).val.app (op U) (a • unitSection k U) =
      e a • (show Sec (dualChartLine k) V from (pr r i).val.app (op U) (unitSection k U)) :=
    ((pr r i).val.app (op U)).hom.map_smul a _
  rw [unit_read] at h
  refine Eq.trans ?_ h.symm
  apply (extract V).injective
  exact Eq.trans (e.apply_symm_apply _).symm (extract_one V (e a)).symm

variable {S : (space k).Modules}

theorem generated (e : S ≅ sectionsLine (base k)) (U : (Z).Opens) (hu : (KUniversal.atlas k).small U)
    (m : Sec S U) : ∃ (a : Γ(Z,U)) (s : Sec S ⊤),
      m = a • S.val.map (homOfLE (show U ≤ ⊤ from le_top)).op s := by
  obtain ⟨a,ha⟩ := spans U hu (e.hom.val.app (op U) m)
  refine ⟨a, e.inv.val.app (op ⊤) (unitSection k ⊤), ?_⟩
  rw [← PresheafOfModules.naturality_apply, unit_res]
  have H := iso_cancel e U m
  rw [ha] at H
  exact H.symm.trans ((e.inv.val.app (op U)).hom.map_smul a _)

end
end GLC1.ProjectiveLine.Infer
