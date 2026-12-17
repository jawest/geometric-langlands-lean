import GLCProjectiveKLineSymbol

/-! Glue the local symbols to a sheaf tensor pairing. The Leibniz law holds on every open. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineCartier.Forms
namespace GLC1.ProjectiveLine.KLine
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective KUniversal Cohomology
variable {k : Type u} [Field k]
local notation "Z" => space k
local notation "S₀" => sectionsForms (base k)

variable {M N L : (space k).Modules}

def Law (δ : Relative k L) (d : underlying M ⟶ underlying N) (B : Bilinear L M N) : Prop :=
  ∀ U a m, act d U (a • m) = B.app U (δ.app U a) m + a • act d U m

def Connection (δ : Relative k L) (d : underlying M ⟶ underlying N) : Prop :=
  ∃ B : Bilinear L M N, IsTensor B ∧ Law δ d B

theorem act_res (d : underlying M ⟶ underlying N) {U V : (Z).Opens} (i : V ⟶ U)
    (m : Sec M U) : N.val.map i.op (act d U m) = act d V (M.val.map i.op m) :=
  (ConcreteCategory.congr_hom (d.val.naturality i.op) m).symm

variable {b : Bool} (x : Line k .geometric b)

theorem symbol_res {U V : (Z).Opens} (i : V ⟶ U) (a : Γ(Z,U)) (m : Sec (sectionsLine x) U) :
    (sectionsForms x).val.map i.op (symbol x U a m) =
      symbol x V ((Z).presheaf.map i.op a) ((sectionsLine x).val.map i.op m) := by
  rw [symbol, symbol, map_sub, act_res, (sectionsLine x).val.map_smul,
    (sectionsForms x).val.map_smul, act_res]
  rfl

theorem signed_connection : Connection (signedD k) (nabla x) := by
  choose B hB hF using local_pair x
  have nat {U V : (Z).Opens} (i : V ⟶ U) (hu : (KUniversal.atlas k).small U)
      (hv : (KUniversal.atlas k).small V) (w : Sec S₀ U) (m : Sec (sectionsLine x) U) :
      (sectionsForms x).val.map i.op (B U hu w m) =
        B V hv ((S₀).val.map i.op w) ((sectionsLine x).val.map i.op m) := by
    obtain ⟨a, f, rfl⟩ := generator (signedD k) (signed_free k) U hu w
    rw [map_smul, LinearMap.smul_apply, hB, (sectionsForms x).val.map_smul, symbol_res,
      (S₀).val.map_smul, ← (signedD k).res]
    change (Z).presheaf.map i.op a • symbol x V _ _ =
      B V hv ((Z).presheaf.map i.op a • (signedD k).app V _) _
    rw [map_smul, LinearMap.smul_apply, hB]
  obtain ⟨c, hc⟩ := (KUniversal.atlas k).glue_bilinear B nat
  refine ⟨c, tensor_of_frames (KUniversal.atlas k) c ?_, ?_⟩
  · intro U hu
    obtain ⟨w, hw, h⟩ := hF U hu
    have e : c.app U w = B U hu w := LinearMap.ext (hc U hu w)
    exact ⟨w, hw, e.symm ▸ h⟩
  · intro U a m
    apply sub_eq_iff_eq_add.mp
    change symbol x U a m = _
    apply (KUniversal.atlas k).detect (N := sectionsForms x) (U := U)
    intro V i hv
    rw [symbol_res, c.res, ← (signedD k).res, hc _ hv, hB]

end
end GLC1.ProjectiveLine.KLine
