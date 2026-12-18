import GLCProjectiveCotangentRelative

/-! Kähler universality on polynomial numerators determines the map on all fractions. The local maps agree by naturality on generators, including across the two charts. -/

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
local notation "R" => Base k
local notation "A" => (Base k)[X]
local notation "Z" => space (Base k)

open KaehlerDifferential
variable {k} {M N : (space (Base k)).Modules} (d : Relative k M) (δ : Relative k N)

def Free : Prop := ∀ i U (hu : U ≤ (chart (Base k) i).opensRange),
  Function.Bijective (fun a : Γ(Z,U) => a • d.app U (param i U hu X))

theorem chart_formula (i : Side.{u}) (U : (Z).Opens) (hu : U ≤ (chart (Base k) i).opensRange)
    (a : A) : δ.app U (param i U hu a) =
      param i U hu (derivative a) • δ.app U (param i U hu X) := by
  rw [← polynomialEquiv_D]
  exact KUniversal.derivative_formula (param i U hu) (δ.app U) (δ.mul U) (δ.constant i U hu)
    (polynomialEquiv R) X (by rw [polynomialEquiv_D,derivative_X]) a

theorem local_factor (free : Free d) (U : (Z).Opens) (hu : (atlas k).small U) :
    ∃ l : Sec M U →ₗ[Γ(Z,U)] Sec N U, ∀ a, l (d.app U a) = δ.app U a := by
  obtain ⟨i,hi⟩ := hu
  let t := param i U hi
  let z := t X
  let e : Γ(Z,U) ≃ₗ[Γ(Z,U)] Sec M U :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (d.app U z)) (free i U hi)
  let l := (LinearMap.toSpanSingleton _ _ (δ.app U z)).comp e.symm.toLinearMap
  have hx : l (d.app U z) = δ.app U z := by
    have he : e 1 = d.app U z := one_smul _ _
    rw [← he]
    change e.symm (e 1) • δ.app U z = _
    rw [e.symm_apply_apply, one_smul]
  have hp (a : A) : l (d.app U (t a)) = δ.app U (t a) := by
    unfold t
    rw [chart_formula d i U hi a, map_smul, hx, chart_formula δ i U hi a]
  refine ⟨l, fun a => ?_⟩
  obtain ⟨s,b,hs,hb⟩ := fractions i U hi a
  have h := hp b
  change a * t s = t b at hb
  rw [← hb, d.mul, δ.mul, map_add, map_smul, map_smul, hp s] at h
  exact hs.smul_left_cancel.mp (add_right_cancel h)

theorem generator (free : Free d) (U : (Z).Opens) (hu : (atlas k).small U) (x : Sec M U) :
    ∃ a f : Γ(Z,U), a • d.app U f = x := by
  obtain ⟨s,hs⟩ := hu
  obtain ⟨a,h⟩ := (free s U hs).2 x
  exact ⟨a,param s U hs X,h⟩

/-- Naturality even when the two subopens use different chart frames. -/
theorem glue_unique (free : Free d) : ∃! u : M ⟶ N, ∀ U a,
    u.val.app (op U) (d.app U a) = δ.app U a := by
  choose L hL using local_factor d δ free
  have nat {U W : (Z).Opens} (i : W ⟶ U) (hu : (atlas k).small U) (hw : (atlas k).small W)
      (x : Sec M U) : N.val.map i.op (L U hu x) = L W hw (M.val.map i.op x) := by
    obtain ⟨a,f,rfl⟩ := generator d free U hu x
    rw [map_smul, hL, N.val.map_smul, M.val.map_smul, ← d.res, ← δ.res, map_smul, hL]
  let m := (atlas k).morphism L nat
  have hm (U : (Z).Opens) (a : Γ(Z,U)) : m.val.app (op U) (d.app U a) = δ.app U a := by
    apply (atlas k).detect (N := N) (U := U)
    intro W i hw
    rw [← PresheafOfModules.naturality_apply, ← d.res, ← δ.res]
    exact ((atlas k).on_patch L nat W hw _).trans (hL W hw _)
  refine ⟨m,hm,?_⟩
  intro n hn
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨U⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change n.val.app (op U) x = m.val.app (op U) x
  apply (atlas k).detect (N := N) (U := U)
  intro W i hw
  rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply]
  obtain ⟨a,f,h⟩ := generator d free W hw (M.val.map i.op x)
  rw [← h, map_smul, map_smul, hn, hm]

end
end GLC1.ProjectiveLine.Cotangent
