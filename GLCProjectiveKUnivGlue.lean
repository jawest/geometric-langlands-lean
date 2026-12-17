import GLCProjectiveKUnivLocal

/-! Glue the local Kähler factorizations into an arbitrary module sheaf using detection on the open cover. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.KUniversal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective
variable (k : Type u) [Field k]
local notation "K" => DualNumber k
local notation "A" => DualNumber k[X]
local notation "B" => DualNumber (LaurentPolynomial k)
local notation "V" => Spec (CommRingCat.of A)
local notation "Z" => space k
local notation "M₀" => ModuleCat.of A A
local notation "M₁" => ModuleCat.of B B
local notation "j" i => Spec.map (CommRingCat.ofHom (Effective.res k i))
local notation "ι" i => chart k i

variable {k} {M N : (space k).Modules} (d : Relative k M) (δ : Relative k N)

theorem generator (free : Free d) (U : (Z).Opens) (hu : (atlas k).small U) (x : Sec M U) :
    ∃ a f : Γ(Z,U), a • d.app U f = x := by
  obtain ⟨s,hs⟩ := hu
  obtain ⟨a,h⟩ := (free s U hs).2 x
  exact ⟨a,param s U hs (coord k),h⟩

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
end GLC1.ProjectiveLine.KUniversal
