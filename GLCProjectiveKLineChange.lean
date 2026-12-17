import GLCProjectiveKLineTensor
import GLCAffineCartierRecoveredTensor

/-! Change the differential frame and transport a connection along isomorphisms of its source and target. The target always represents a tensor product. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular
open GLCAffineCartier.Forms (PairAt Bilinear IsTensor tensor_of_frames)
namespace GLC1.ProjectiveLine.KLine
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective KUniversal Cohomology
variable {k : Type u} [Field k]
local notation "Z" => space k
local notation "S₀" => sectionsForms (base k)

open GLCAffineCartier.Signed (precompose tensor_iso onSecond)
open GLCAffineCartier.Recovery (tensor_second)
variable {L M N P Q : (space k).Modules} {d : underlying M ⟶ underlying N}
  {d' : underlying P ⟶ underlying Q}

/-- Only the scalar frame changes. The additive sheaf operator is identical. -/
theorem reframe {T : (space k).Modules} (δ : Relative k L) (e : L ≅ T) :
    Connection (δ.map e.hom) d ↔ Connection δ d := by
  constructor
  · rintro ⟨b,hb,h⟩
    exact ⟨precompose e.hom b, tensor_iso e b hb, h⟩
  · rintro ⟨b,hb,h⟩
    refine ⟨precompose e.inv b, tensor_iso e.symm b hb, ?_⟩
    intro U a m
    rw [h U a m]
    exact congrArg (fun w => b.app U w m + a • act d U m)
      (iso_cancel e U (δ.app U a)).symm

theorem intrinsic_iff :
    Connection (differential k) d ↔ Connection (signedD k) d :=
  reframe (signedD k) (DualForms.comparison (base k))

def post (b : Bilinear L M N) (f : N ⟶ Q) : Bilinear L M Q where
  app U := (LinearMap.llcomp Γ(Z,U) (Sec M U) (Sec N U) (Sec Q U)
    (show Sec N U →ₗ[Γ(Z,U)] Sec Q U from (f.val.app (op U)).hom)).comp (b.app U)
  res := by
    intro U V i w m
    change Q.val.map i.op (f.val.app (op U) (b.app U w m)) = _
    rw [← PresheafOfModules.naturality_apply, b.res]
    rfl

theorem post_tensor (b : Bilinear L M N) (e : N ≅ Q) (hb : IsTensor b) :
    IsTensor (post b e.hom) := by
  intro G c
  obtain ⟨g,h,uniq⟩ := hb G c
  refine ⟨e.inv ≫ g, ?_, ?_⟩
  · intro U w m
    exact (congrArg (g.val.app (op U)) (iso_cancel e U (b.app U w m))).trans (h U w m)
  · intro f hf
    have hfg : e.hom ≫ f = g := uniq _ hf
    rw [← hfg, e.inv_hom_id_assoc]

theorem recover (δ : Relative k L) (a : M ≅ P) (c : N ≅ Q)
    (h : d ≫ forgetMap c.hom = forgetMap a.hom ≫ d') (hc : Connection δ d') :
    Connection δ d := by
  obtain ⟨b,hb,hl⟩ := hc
  refine ⟨post (onSecond b a.hom) c.inv,
    post_tensor _ c.symm (tensor_second a b hb), ?_⟩
  intro U r m
  have value (x : Sec M U) :
      act d U x = c.inv.val.app (op U) (act d' U (a.hom.val.app (op U) x)) := by
    have e : c.hom.val.app (op U) (act d U x) = act d' U (a.hom.val.app (op U) x) :=
      congrArg (fun f : underlying M ⟶ underlying Q => f.val.app (op U) x) h
    rw [← e, iso_cancel]
  rw [value, value m, map_smul, hl U r _, map_add, map_smul]
  rfl

end
end GLC1.ProjectiveLine.KLine
