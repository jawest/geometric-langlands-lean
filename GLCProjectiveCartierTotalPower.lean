import GLCProjectiveCartierTotalContraction
import GLCProjectiveCartierTotalTwists

/-! The power map fixes the ground field. On preserved opens the direct image identifies linearly with the original sections. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
namespace GLC1.ProjectiveLine.Cartier.Pushed
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 180000
open TwoChart
variable (k : Type u) [Field k]
local notation "Z" => model k

open GLCSchemeModulePullback Sections
variable (p : ℕ)
local notation "F" => Cartier.Global.power k p

theorem power_base : F ≫ base k = base k := by
  apply (cover k).hom_ext
  intro i
  rw [cover_map, ← Category.assoc, Cartier.Global.chart_power, Category.assoc, chartMap_base,
    chartBase, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun a => expand_C p a)))

theorem power_scalar (U : (Z).Opens) (a : k) :
    (F).app U (scalars k U a) = scalars k ((F) ⁻¹ᵁ U) a := by
  have h : (F).appTop (baseScalars k a) = baseScalars k a := by
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ (base k).appTop ≫ (F).appTop) a = _
    rw [← Scheme.comp_appTop, power_base]
    rfl
  let i := (homOfLE (show U ≤ ⊤ from le_top)).op
  change ((Z).presheaf.map i ≫ (F).app U) (baseScalars k a) = _
  rw [Scheme.Hom.naturality, CommRingCat.comp_apply]
  exact congrArg ((Z).presheaf.map
    (homOfLE (show (F) ⁻¹ᵁ U ≤ ⊤ from le_top)).op) h

private def scale {R : RingCat.{u}} (V : ModuleCat.{u} R) (x : V) (r : R) : V := r • x

def direct (M : (Z).Modules) (U : (Z).Opens) :
    S k ((push F).obj M) U ≃ₗ[k] S k M ((F) ⁻¹ᵁ U) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := congrArg (scale (M.val.obj (op ((F) ⁻¹ᵁ U))) x) (power_scalar k p U a)

def identify (M : (Z).Modules) {U V : (Z).Opens} (h : U = V) :
    S k M U ≃ₗ[k] S k M V := by subst V; exact LinearEquiv.refl _ _

def onFixed (M : (Z).Modules) (U : (Z).Opens) (h : (F) ⁻¹ᵁ U = U) :
    S k ((push F).obj M) U ≃ₗ[k] S k M U :=
  (direct k p M U).trans (identify k M h)

private theorem move_res (M : (Z).Modules) {U V U' V' : (Z).Opens}
    (h : U' = U) (g : V' = V) (e : V ≤ U) (e' : V' ≤ U') (x : S k M U') :
    identify k M g (res M e' x) = res M e (identify k M h x) := by
  subst U' V'
  rfl

theorem fixed_res (M : (Z).Modules) {U V : (Z).Opens}
    (h : (F) ⁻¹ᵁ U = U) (g : (F) ⁻¹ᵁ V = V) (e : V ≤ U)
    (x : S k ((push F).obj M) U) :
    onFixed k p M V g (res _ e x) = res M e (onFixed k p M U h x) :=
  move_res k M h g e ((F).preimage_le_preimage_of_le e) x

variable [NeZero p]
theorem meet_preimage : (F) ⁻¹ᵁ meet k = meet k :=
  congrArg₂ (· ⊓ ·) (PowerCover.chart_preimage k p Side.zero)
    (PowerCover.chart_preimage k p Side.infinity)

def fixedFaces (M : (Z).Modules) :
    C₀ k ((push F).obj M) ≃ₗ[k] C₀ k M :=
  (onFixed k p M _ (PowerCover.chart_preimage k p Side.zero)).prodCongr
    (onFixed k p M _ (PowerCover.chart_preimage k p Side.infinity))

def fixedEdge (M : (Z).Modules) :
    C₁ k ((push F).obj M) ≃ₗ[k] C₁ k M :=
  onFixed k p M _ (meet_preimage k p)

theorem fixed_square (M : (Z).Modules) (x : C₀ k ((push F).obj M)) :
    fixedEdge k p M (δ _ x) = δ M (fixedFaces k p M x) := by
  change fixedEdge k p M (res _ inf_le_left x.1 - res _ inf_le_right x.2) = _
  rw [map_sub]
  exact congrArg₂ (· - ·)
    (fixed_res k p M (PowerCover.chart_preimage k p Side.zero) (meet_preimage k p) inf_le_left x.1)
    (fixed_res k p M (PowerCover.chart_preimage k p Side.infinity) (meet_preimage k p) inf_le_right x.2)

end
end GLC1.ProjectiveLine.Cartier.Pushed
