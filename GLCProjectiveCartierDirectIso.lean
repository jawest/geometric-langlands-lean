import GLCProjectiveCartierClear

/-! All-open comparison for the regular module over a ring map with
principal-ideal source. No finiteness or flatness of that map is needed. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCAffineTildeHomUnique GLCAffineTildeLocalQuotient GLCSchemeModulePullback
open GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cartier.Direct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
local notation "A" => Spec (CommRingCat.of R)
local notation "B" => Spec (CommRingCat.of S)
local notation "F" => Spec.map (CommRingCat.ofHom φ)

variable [IsPrincipalIdealRing R]

theorem compare_injective (U : (A).Opens) :
    Function.Injective ((compare φ).val.app (op U)) := by
  apply (injective_iff_map_eq_zero ((compare φ).val.app (op U)).hom).mpr
  intro x hx
  apply Subtype.ext
  funext q
  obtain ⟨V, hV, i, m, d, h⟩ := x.2 q
  let y : Sec (tilde (restricted φ)) V := (tilde (restricted φ)).val.map i.op x
  have e : StructureSheaf.toOpen R V d • y = numerator (restricted φ) V m := by
    apply Subtype.ext
    funext z
    change algebraMap R (Localization.AtPrime z.1.asIdeal) d • x.1 (i z) = _
    rw [algebraMap_smul]
    exact (h z).2
  have hy : (compare φ).val.app (op V) y = 0 := by
    dsimp only [y]
    rw [PresheafOfModules.naturality_apply]
    exact (congrArg ((target φ).val.map i.op) hx).trans (map_zero _)
  have hm : StructureSheaf.toOpen S (F ⁻¹ᵁ V) m = 0 := by
    have he := congrArg ((compare φ).val.app (op V)) e
    rw [compare_num] at he
    exact he.symm.trans ((((compare φ).val.app (op V)).hom.map_smul _ y).trans
      (by rw [hy, smul_zero]))
  have hu := scalar_isUnit V d (fun z hz => (h ⟨z, hz⟩).1)
  have hz : y = 0 := hu.smul_left_cancel.mp (by rw [smul_zero, e, vanish φ V m hm])
  exact congrFun (Subtype.ext_iff.mp hz) ⟨q.1, hV⟩

theorem compare_surjective (U : (A).Opens) :
    Function.Surjective ((compare φ).val.app (op U)) := by
  intro x
  obtain ⟨r, m, hu, h⟩ := scale φ U x
  refine ⟨hu.unit⁻¹ • (show Sec (tilde (restricted φ)) U from numerator (restricted φ) U m),
    hu.smul_left_cancel.mp ?_⟩
  rw [← ((compare φ).val.app (op U)).hom.map_smul, h]
  exact (congrArg ((compare φ).val.app (op U)) (smul_inv_smul hu.unit
    (show Sec (tilde (restricted φ)) U from numerator (restricted φ) U m))).trans
      (compare_num φ U m)

def directIso : tilde (restricted φ) ≅ target φ :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun U => (LinearEquiv.ofBijective
      ((compare φ).val.app U).hom ⟨compare_injective φ U.unop,
        compare_surjective φ U.unop⟩).toModuleIso)
      (fun _ _ i => (compare φ).val.naturality i))

theorem directIso_num (U : (A).Opens) (m : S) :
    (directIso φ).hom.val.app (op U) (numerator (restricted φ) U m) =
      StructureSheaf.toOpen S (F ⁻¹ᵁ U) m :=
  compare_num φ U m

end
end GLC1.ProjectiveLine.Cartier.Direct
