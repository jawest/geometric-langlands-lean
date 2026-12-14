import GLCAffineTildeBaseChangeMap
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Uniqueness in the affine mapping property (Stacks Project, Tag 01I7). -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
namespace GLCAffineTildeHomUnique
noncomputable section
universe u
variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
local notation "X" => Spec (CommRingCat.of R)
set_option warningAsError true
set_option maxHeartbeats 1500000

/-- The section with constant numerator and denominator one. -/
def numerator (U : (X).Opens) (m : M) : (tilde M).val.obj (op U) :=
  Tilde.const M m 1 U (fun _ _ => Submonoid.one_mem _)

private theorem map_res {F G : (X).Modules} (f : F ⟶ G)
    {U V : (X).Opens} (i : V ⟶ U) (s : F.val.obj (op U)) :
    f.val.app (op V) (F.val.map i.op s) = G.val.map i.op (f.val.app (op U) s) := by
  exact congrArg (fun k => k s) (f.val.naturality i.op)

private theorem scalar_isUnit (U : (X).Opens) (d : R)
    (hd : ∀ p ∈ U, d ∈ (p : PrimeSpectrum.Top R).asIdeal.primeCompl) :
    IsUnit (StructureSheaf.toOpen R U d) := by
  let i : U ⟶ PrimeSpectrum.basicOpen d := homOfLE (fun p hp => hd p hp)
  exact (Spec.structureSheaf R).val.map i.op |>.hom.isUnit_map
    (StructureSheaf.isUnit_to_basicOpen_self R d)

private def fraction (U : (X).Opens) (m : M) (d : R)
    (hd : ∀ p ∈ U, d ∈ (p : PrimeSpectrum.Top R).asIdeal.primeCompl) :
    (tilde M).val.obj (op U) := Tilde.const M m d U hd

private theorem smul_fraction (U : (X).Opens) (m : M) (d : R)
    (hd : ∀ p ∈ U, d ∈ (p : PrimeSpectrum.Top R).asIdeal.primeCompl) :
    (StructureSheaf.toOpen R U d) • fraction M U m d hd = numerator M U m := by
  apply Subtype.eq
  funext p
  change (algebraMap R (Localization.AtPrime p.1.asIdeal) d) •
    LocalizedModule.mk m ⟨d, hd p.1 p.2⟩ = LocalizedModule.mk m 1
  rw [algebraMap_smul, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
  exact ⟨1, by simp⟩

/-- Maps from an affine module sheaf agree if they agree on global numerator sections.
The target is any sheaf of modules, not necessarily quasi-coherent. -/
theorem hom_ext_of_numerator {G : (X).Modules} {f g : tilde M ⟶ G}
    (h : ∀ m, f.val.app (op (⊤ : (X).Opens)) (numerator M ⊤ m) =
      g.val.app (op (⊤ : (X).Opens)) (numerator M ⊤ m)) : f = g := by
  classical
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  let U' := U.unop
  have hc (p : U') := Tilde.exists_const M U' s p.1 p.2
  choose V hp i m d hd hs using hc
  let G' := (SheafOfModules.toSheaf _).obj G
  have hcover : U' ≤ iSup V := fun p hp' => Opens.mem_iSup.mpr ⟨⟨p, hp'⟩, hp ⟨p, hp'⟩⟩
  refine TopCat.Sheaf.eq_of_locally_eq' G' V U' i hcover _ _ (fun p => ?_)
  change G.val.map (i p).op (f.val.app U s) = G.val.map (i p).op (g.val.app U s)
  rw [← map_res f, ← map_res g]
  change f.val.app (op (V p)) (M.tildeInModuleCat.map (i p).op s) =
    g.val.app (op (V p)) (M.tildeInModuleCat.map (i p).op s)
  rw [← hs p]
  change f.val.app (op (V p)) (fraction M (V p) (m p) (d p) (hd p)) =
    g.val.app (op (V p)) (fraction M (V p) (m p) (d p) (hd p))
  apply (scalar_isUnit (V p) (d p) (hd p)).smul_left_cancel.mp
  rw [← map_smul, ← map_smul, smul_fraction]
  let j : V p ⟶ (⊤ : (X).Opens) := homOfLE le_top
  exact (map_res f j (numerator M ⊤ (m p))).trans
    ((congrArg (fun t => G.val.map j.op t) (h (m p))).trans
      (map_res g j (numerator M ⊤ (m p))).symm)

end
end GLCAffineTildeHomUnique
