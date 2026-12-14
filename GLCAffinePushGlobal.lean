import GLCAffineTildeHomEquiv
import GLCSchemeModulePullback

/-! Actual global sections under pushforward along a map of affine schemes. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCAffineTildeLocalQuotient GLCAffineTildeHomEquiv GLCSchemeModulePullback
namespace GLCAffinePushGlobal
noncomputable section
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
local notation "F" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "AR" => Spec (CommRingCat.of R)
local notation "AS" => Spec (CommRingCat.of S)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

theorem app_top_const (r : R) :
    (F).app ⊤ (globalRingMap R r) = globalRingMap S (algebraMap R S r) := by
  have h := toPushUnit_specFraction (CommRingCat.ofHom (algebraMap R S))
    (⊤ : (AR).Opens) r 1 (fun p _ => p.asIdeal.primeCompl.one_mem)
  rw [toPushUnit_app] at h
  change (F).app ⊤ ((StructureSheaf.toOpen R ⊤) r) =
    (StructureSheaf.toOpen S ⊤) (algebraMap R S r)
  rw [StructureSheaf.toOpen_eq_const, StructureSheaf.toOpen_eq_const]
  simpa only [map_one] using h

/-- Affine pushforward restricts scalars on the actual module of global sections. -/
def pushGlobal (G : (AS).Modules) :
    Global ((push F).obj G) ≃ₗ[R] ↑((ModuleCat.restrictScalars (algebraMap R S)).obj (Global G)) where
  toEquiv := pushTop F G
  map_add' := fun _ _ => rfl
  map_smul' := fun r x => by
    let y : ↑(G.val.obj (op ⊤)) := x
    change ((F).app ⊤ (globalRingMap R r)) • y = (globalRingMap S (algebraMap R S r)) • y
    rw [app_top_const]

theorem pushGlobal_apply (G : (AS).Modules) (x : Global ((push F).obj G)) :
    pushGlobal G x = pushTop F G x := rfl

theorem pushGlobal_natural {G H : (AS).Modules} (h : G ⟶ H)
    (x : Global ((push F).obj G)) :
    pushGlobal H (globalMap ((push F).map h) x) =
      ((ModuleCat.restrictScalars (algebraMap R S)).map (globalMap h)) (pushGlobal G x) := rfl

end
end GLCAffinePushGlobal
