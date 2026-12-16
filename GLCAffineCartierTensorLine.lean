import GLCAffineCartierSymbol

/-!
# The connection target represents the tensor product

This uses the universal property for bilinear maps on sheaves. No claim
that presheaf tensor products already satisfy the sheaf condition is needed.
-/

open CategoryTheory Opposite AlgebraicGeometry
open GLC1.ProjectiveLine.TwoChart (model Side chartMap)
namespace GLCAffineCartier.Forms
open Regular Geometry TwoChart
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
  (P : Connections k p)
local notation "Z" => model k
local notation "D" => universalD k p
local notation "M" => sheaf (forgetPair P)
local notation "T₁" => forms P

theorem tensor_target :
    ∃ b : Bilinear (omega k) M T₁, IsTensor b ∧
      ∀ U a x, nabla P U (a • x) = b.app U ((D).app U a) x + a • nabla P U x := by
  choose B hB hF using symbol_chart P
  have nat {U V : (Z).Opens} (i : V ⟶ U) (hu : (atlas k).small U)
      (hv : (atlas k).small V) (w : Sec (omega k) U) (x : Sec M U) :
      (T₁).val.map i.op (B U hu w x) =
        B V hv ((omega k).val.map i.op w) ((M).val.map i.op x) := by
    obtain ⟨a, f, rfl⟩ := generator p U hu w
    rw [map_smul, LinearMap.smul_apply, hB, (T₁).val.map_smul, symbol_res,
      (omega k).val.map_smul, ← (D).res]
    change (Z).presheaf.map i.op a • symbol P V _ _ =
      B V hv ((Z).presheaf.map i.op a • (D).app V _) _
    rw [map_smul, LinearMap.smul_apply, hB]
  obtain ⟨b, hb⟩ := (atlas k).glue_bilinear B nat
  refine ⟨b, tensor_of_frames (atlas k) b ?_, ?_⟩
  · intro U hu
    obtain ⟨w, hw, h⟩ := hF U hu
    have e : b.app U w = B U hu w := LinearMap.ext (hb U hu w)
    exact ⟨w, hw, e.symm ▸ h⟩
  · intro U a x
    apply sub_eq_iff_eq_add.mp
    change symbol P U a x = _
    apply (atlas k).detect (N := T₁) (U := U)
    intro V i hv
    rw [symbol_res, b.res, ← (D).res, hb _ hv, hB]

end
end GLCAffineCartier.Forms
