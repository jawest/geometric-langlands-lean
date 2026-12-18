import GLCProjectiveCotangentSymbol

/-! The glued target for every compatible potential is a tensor product with the representing sheaf. The given additive operator obeys Leibniz for this tensor pairing on all opens. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Cotangent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
variable (k : Type u) [Field k]
local notation "B" => LaurentPolynomial (Base k)
local notation "Z" => space (Base k)
local notation "F₀" => glued (form (1 : Bˣ))

open GLCAffineCartier.Forms (PairAt Bilinear IsTensor tensor_of_frames)
open Cohomology
variable {k}
variable {M N L : (space (Base k)).Modules}

def Law (δ : Relative k L) (d : underlying M ⟶ underlying N) (β : Bilinear L M N) : Prop :=
  ∀ U a m, act d U (a • m) = β.app U (δ.app U a) m + a • act d U m

def Connection (δ : Relative k L) (d : underlying M ⟶ underlying N) : Prop :=
  ∃ β : Bilinear L M N, IsTensor β ∧ Law δ d β

theorem act_res (d : underlying M ⟶ underlying N) {U V : (Z).Opens} (i : V ⟶ U)
    (m : Sec M U) : N.val.map i.op (act d U m) = act d V (M.val.map i.op m) :=
  (ConcreteCategory.congr_hom (d.val.naturality i.op) m).symm

variable {t : (LaurentPolynomial (Base k))ˣ} {w : (Base k)[X] × (Base k)[X]} (h : NilGauge.Compatible t w)

theorem symbol_res {U V : (Z).Opens} (i : V ⟶ U) (a : Γ(Z,U)) (m : Sec (glued (line t)) U) :
    (glued (form t)).val.map i.op (symbol h U a m) =
      symbol h V ((Z).presheaf.map i.op a) ((glued (line t)).val.map i.op m) := by
  rw [symbol, symbol, map_sub, act_res, (glued (line t)).val.map_smul,
    (glued (form t)).val.map_smul, act_res]
  rfl

theorem signed_connection : Connection (signedD k) (nabla k h) := by
  choose β hB hF using local_pair h
  have nat {U V : (Z).Opens} (i : V ⟶ U) (hu : (atlas k).small U)
      (hv : (atlas k).small V) (w : Sec F₀ U) (m : Sec (glued (line t)) U) :
      (glued (form t)).val.map i.op (β U hu w m) =
        β V hv ((F₀).val.map i.op w) ((glued (line t)).val.map i.op m) := by
    obtain ⟨a, f, rfl⟩ := generator (signedD k) (signed_free k) U hu w
    rw [map_smul, LinearMap.smul_apply, hB, (glued (form t)).val.map_smul, symbol_res,
      (F₀).val.map_smul, ← (signedD k).res]
    change (Z).presheaf.map i.op a • symbol h V _ _ =
      β V hv ((Z).presheaf.map i.op a • (signedD k).app V _) _
    rw [map_smul, LinearMap.smul_apply, hB]
  obtain ⟨c, hc⟩ := (atlas k).glue_bilinear β nat
  refine ⟨c, tensor_of_frames (atlas k) c ?_, ?_⟩
  · intro U hu
    obtain ⟨w, hw, h⟩ := hF U hu
    have e : c.app U w = β U hu w := LinearMap.ext (hc U hu w)
    exact ⟨w, hw, e.symm ▸ h⟩
  · intro U a m
    apply sub_eq_iff_eq_add.mp
    change symbol h U a m = _
    apply (atlas k).detect (N := glued (form t)) (U := U)
    intro V i hv
    rw [symbol_res, c.res, ← (signedD k).res, hc _ hv, hB]

end
end GLC1.ProjectiveLine.Cotangent
