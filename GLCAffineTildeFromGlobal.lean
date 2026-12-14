import GLCAffineTildeQuotientSMul

/-! Existence in the affine mapping property (Stacks Project, Tag 01I7). -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCAffineTildeLocalQuotient GLCAffineTildeQuotientGluing
open GLCAffineTildeQuotientAdd GLCAffineTildeQuotientSMul
namespace GLCAffineTildeFromGlobal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R}
variable {G : (Spec (CommRingCat.of R)).Modules} (a : M ⟶ Global G)
local notation "O" => Opens (PrimeSpectrum.Top R)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

/-- The glued assignment as an actual sheaf-of-modules morphism. -/
def fromGlobal : tilde M ⟶ G where
  val :=
    { app := fun U => ModuleCat.ofHom (X := (tilde M).val.obj U) (Y := G.val.obj U)
        { toFun := fun s => onSections (G := G) a s
          map_add' := fun s t => onSections_add (G := G) a s t
          map_smul' := fun r s => onSections_smul (G := G) a r s }
      naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        exact (onSections_res (G := G) a i.unop s).symm }

/-- On a fraction on any open, the morphism gives the prescribed local quotient. -/
theorem fromGlobal_fraction (U : O) (m : M) (d : R) (hd : U ≤ PrimeSpectrum.basicOpen d) :
    (fromGlobal (G := G) a).val.app (op U) (Tilde.const M m d U (fun _ h => hd h)) =
      quotient (G := G) a U m d hd :=
  onSections_const (G := G) a U m d hd

/-- On a global numerator m/1, the morphism recovers the input module map. -/
theorem fromGlobal_numerator (m : M) :
    (fromGlobal (G := G) a).val.app (op (⊤ : O))
      (GLCAffineTildeHomUnique.numerator M ⊤ m) = a m := by
  have hd : (⊤ : O) ≤ PrimeSpectrum.basicOpen (1 : R) :=
    fun p _ => Submonoid.one_mem p.asIdeal.primeCompl
  change (fromGlobal (G := G) a).val.app (op (⊤ : O))
      (Tilde.const M m 1 ⊤ (fun _ h => hd h)) = a m
  rw [fromGlobal_fraction (G := G) a ⊤ m 1 hd]
  apply (quotient_eq_iff (G := G) a ⊤ m 1 hd _).2
  rw [map_one, one_smul]
  let H := (SheafOfModules.toSheaf _).obj G
  change H.val.map (homOfLE (le_top : (⊤ : O) ≤ ⊤)).op (a m) = a m
  have hi : (homOfLE (le_top : (⊤ : O) ≤ ⊤)) = 𝟙 (⊤ : O) := Subsingleton.elim _ _
  rw [hi, op_id, H.val.map_id, ConcreteCategory.id_apply]

end
end GLCAffineTildeFromGlobal
