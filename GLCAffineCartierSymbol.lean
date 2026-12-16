import GLCAffineCartierUniversal
import GLCAffineCartierBilinear

/-!
# The Leibniz symbol in the two frames

Over a chart the same coordinate identifies the scalar form line with
the functions and the module-valued form target with the original module.
In these identifications the connection symbol is multiplication.
-/

open CategoryTheory Opposite AlgebraicGeometry
open GLCSchemeModulePullback
open GLC1.ProjectiveLine.TwoChart (model Side chartMap)
namespace GLCAffineCartier.Forms
open Regular Geometry TwoChart
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
local notation "Z" => model k
local notation "D" => universalD k p

section
variable {M N : (model k).Modules} (d : ∀ U, Sec M U →+ Sec N U)
  (s : Side.{u}) {F : (line k).Modules}
  (m : M ⟶ (push (chartMap k s)).obj F) (n : N ⟶ (push (chartMap k s)).obj F)
  (L : FlatChart k p F)
local notation "j" => chartMap k s

private theorem local_symbol (U : (Z).Opens) (hu : U ≤ (j).opensRange)
    (hm : Function.Bijective (m.val.app (op U))) (hn : Function.Bijective (n.val.app (op U)))
    (hd : ∀ x, n.val.app (op U) (d U x) = L.D.app (j ⁻¹ᵁ U) (m.val.app (op U) x)) :
    ∃ B : PairAt (omega k) M N U,
      (∀ a x, B ((D).app U a) x = d U (a • x) - a • d U x) ∧
      ∃ w : Sec (omega k) U, Function.Bijective (fun a : Γ(Z, U) => a • w) ∧
        Function.Bijective (B w) := by
  let w := (D).app U (parameter s U hu Polynomial.X)
  let e : Γ(Z, U) ≃ₗ[Γ(Z, U)] Sec (omega k) U :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ w) (free_coordinate p s U hu)
  let fm : Sec M U →ₗ[Γ(Z, U)] Sec ((push j).obj F) U := (m.val.app (op U)).hom
  let fn : Sec N U →ₗ[Γ(Z, U)] Sec ((push j).obj F) U := (n.val.app (op U)).hom
  let v : Sec M U ≃ₗ[Γ(Z, U)] Sec N U :=
    (LinearEquiv.ofBijective fm hm).trans
      (LinearEquiv.ofBijective fn hn).symm
  have hv (x : Sec M U) : n.val.app (op U) (v x) = m.val.app (op U) x :=
    (LinearEquiv.ofBijective fn hn).apply_symm_apply (fm x)
  let B : PairAt (omega k) M N U :=
    (LinearMap.toSpanSingleton _ _ v.toLinearMap).comp e.symm.toLinearMap
  have he (a : Γ(Z, U)) :
      (j).app U (e.symm ((D).app U a)) = derive (scalar k p) (j ⁻¹ᵁ U) ((j).app U a) := by
    have hr (b : Γ(Z, U)) : read k s U (e b) = (j).app U b := by
      change read k s U (b • w) = _
      rw [read_smul, show read k s U w = 1 from coordinate_read p s U hu, mul_one]
    rw [← hr, e.apply_symm_apply]
    exact read_d k p s U a
  refine ⟨B, ?_, w, free_coordinate p s U hu, ?_⟩
  · intro a x
    apply hn.1
    change n.val.app (op U) (e.symm ((D).app U a) • v x) = _
    have sn : n.val.app (op U) (a • d U x) = a • n.val.app (op U) (d U x) :=
      fn.map_smul _ _
    have sm : m.val.app (op U) (a • x) = a • m.val.app (op U) x :=
      fm.map_smul _ _
    rw [map_smul, hv, map_sub, sn, hd, hd, sm]
    let y : Sec F (j ⁻¹ᵁ U) := m.val.app (op U) x
    change (j).app U (e.symm ((D).app U a)) • y =
      L.D.app _ ((j).app U a • y) - (j).app U a • L.D.app _ y
    rw [he, L.leibniz, add_sub_cancel_right]
  · have hw : e.symm w = 1 := e.symm_apply_eq.mpr (one_smul _ _).symm
    have hB : B w = v.toLinearMap := by
      change e.symm w • v.toLinearMap = _
      rw [hw, one_smul]
    rw [hB]
    exact v.bijective

end

variable (P : Connections k p)
local notation "M" => sheaf (forgetPair P)
local notation "N" => forms P
local notation "H" => intersection k
local notation "a₀" => Descent.zeroFrame (forgetPair P)
local notation "a₁" => Descent.infinityFrame (forgetPair P)

def symbol (U : (Z).Opens) (a : Γ(Z, U)) (x : Sec M U) : Sec N U :=
  nabla P U (a • x) - a • nabla P U x

theorem symbol_res {U V : (Z).Opens} (i : V ⟶ U) (a : Γ(Z, U)) (x : Sec M U) :
    (N).val.map i.op (symbol P U a x) =
      symbol P V ((Z).presheaf.map i.op a) ((M).val.map i.op x) := by
  rw [symbol, symbol, map_sub, ← nabla_res, (M).val.map_smul, (N).val.map_smul, ← nabla_res]
  rfl

theorem symbol_chart (U : (Z).Opens) (hu : (atlas k).small U) :
    ∃ B : PairAt (omega k) M N U,
      (∀ a x, B ((D).app U a) x = symbol P U a x) ∧
      ∃ w : Sec (omega k) U, Function.Bijective (fun a : Γ(Z, U) => a • w) ∧
        Function.Bijective (B w) := by
  obtain ⟨s, hs⟩ := hu
  cases s
  · exact local_symbol (nabla P) Side.zero (left H a₀ a₁) (left H (a₀ ≪≫ formChange P) a₁)
      (regularChart P.zero.affine) U hs (left_bijective H a₀ a₁ U hs)
      (left_bijective H (a₀ ≪≫ formChange P) a₁ U hs) (nabla_zero P U)
  · exact local_symbol (nabla P) Side.infinity (right H a₀ a₁) (right H (a₀ ≪≫ formChange P) a₁)
      (regularChart P.infinity.affine) U hs (right_bijective H a₀ a₁ U hs)
      (right_bijective H (a₀ ≪≫ formChange P) a₁ U hs) (nabla_infinity P U)

end
end GLCAffineCartier.Forms
