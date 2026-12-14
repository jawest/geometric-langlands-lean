import GLCAffineTildeQuotientAdd

/-! Linearity for the actual structure-sheaf action on the affine gluing assignment. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCAffineTildeLocalQuotient GLCAffineTildeQuotientGluing GLCAffineTildeQuotientAdd
namespace GLCAffineTildeQuotientSMul
noncomputable section
universe u
variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R}
variable {G : (Spec (CommRingCat.of R)).Modules} (a : M ⟶ Global G)
local notation "O" => Opens (PrimeSpectrum.Top R)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

/-- The constant affine fraction with its actual structure-sheaf module action. -/
def sectionFraction (U : O) (m : M) (d : R) (hd : U ≤ PrimeSpectrum.basicOpen d) :
    (tilde M).val.obj (op U) := Tilde.const M m d U (fun _ h => hd h)

theorem const_smul (U : O) (r e : R) (m : M) (d : R)
    (he : U ≤ PrimeSpectrum.basicOpen e) (hd : U ≤ PrimeSpectrum.basicOpen d) :
    StructureSheaf.const R r e U (fun _ h => he h) • sectionFraction U m d hd =
      sectionFraction U (r • m) (e * d) (denom_mul he hd) := by
  apply Subtype.eq
  funext p
  change IsLocalization.mk' (Localization.AtPrime p.1.asIdeal) r
      (⟨e, he p.2⟩ : p.1.asIdeal.primeCompl) •
      LocalizedModule.mk m (⟨d, hd p.2⟩ : p.1.asIdeal.primeCompl) =
    LocalizedModule.mk (r • m) (⟨e * d, denom_mul he hd p.2⟩ : p.1.asIdeal.primeCompl)
  exact LocalizedModule.mk'_smul_mk (T := Localization.AtPrime p.1.asIdeal)
    r m ⟨e, he p.2⟩ ⟨d, hd p.2⟩

theorem quotient_smul_fraction (U : O) (r e : R) (m : M) (d : R)
    (he : U ≤ PrimeSpectrum.basicOpen e) (hd : U ≤ PrimeSpectrum.basicOpen d) :
    quotient (G := G) a U (r • m) (e * d) (denom_mul he hd) =
      StructureSheaf.const R r e U (fun _ h => he h) • quotient (G := G) a U m d hd := by
  apply (quotient_eq_iff (G := G) a U _ _ _ _).2
  rw [localNumerator_smul]
  let k := StructureSheaf.toOpen R U
  let c := StructureSheaf.const R r e U (fun _ h => he h)
  let q := quotient (G := G) a U m d hd
  have hk : k e * c = k r := by
    dsimp only [k, c]
    rw [StructureSheaf.toOpen_eq_const, StructureSheaf.toOpen_eq_const]
    exact StructureSheaf.const_mul_cancel' R r e 1 U _ _
  change k r • localNumerator (G := G) a U m = k (e * d) • c • q
  rw [map_mul, ← mul_smul, mul_comm (k e) (k d), mul_assoc, hk, mul_comm (k d) (k r), mul_smul]
  exact congrArg (fun x => k r • x) (scalar_quotient (G := G) a U m d hd).symm

/-- The glued assignment is linear for the varying ring of actual sections. -/
theorem onSections_smul {U : O} (r : (Spec.structureSheaf R).val.obj (op U))
    (s : (tilde M).val.obj (op U)) :
    onSections (G := G) a (r • s) = r • onSections (G := G) a s := by
  classical
  have hr (p : U) := StructureSheaf.exists_const R U r p.1 p.2
  choose W hp j num den hd hs using hr
  have hq (p : U) := Opens.mem_iSup.mp (chart_cover (M := M) s p.2)
  choose q hq' using hq
  let V (p : U) := W p ⊓ (q p).V
  let l (p : U) : V p ⟶ W p := Opens.infLELeft _ _
  let i (p : U) : V p ⟶ U := l p ≫ j p
  have hc : U ≤ iSup V := fun p hp' =>
    Opens.mem_iSup.mpr ⟨⟨p, hp'⟩, ⟨hp ⟨p, hp'⟩, hq' ⟨p, hp'⟩⟩⟩
  let H := (SheafOfModules.toSheaf _).obj G
  refine TopCat.Sheaf.eq_of_locally_eq' H V U i hc _ _ (fun p => ?_)
  let q' := (q p).shrink (Opens.infLERight (W p) (q p).V)
  let he : V p ≤ PrimeSpectrum.basicOpen (den p) := fun x hx => hd p x hx.1
  have hR : (Spec.structureSheaf R).val.map (i p).op r =
      StructureSheaf.const R (num p) (den p) (V p) (fun _ h => he h) := by
    dsimp only [i]
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← hs p, StructureSheaf.res_const]
  have hM : (tilde M).val.map (i p).op s = sectionFraction (V p) q'.m q'.d q'.unit_on := by
    have hi : q'.i = i p := Subsingleton.elim _ _
    exact (congrArg (fun j' => M.tildeInModuleCat.map j'.op s) hi).symm.trans
      q'.eq_fraction.symm
  change G.val.map (i p).op (onSections (G := G) a (r • s)) =
    G.val.map (i p).op (r • onSections (G := G) a s)
  rw [G.val.map_smul, onSections_res, onSections_res]
  change onSections (G := G) a ((tilde M).val.map (i p).op (r • s)) =
    (Spec.structureSheaf R).val.map (i p).op r •
      onSections (G := G) a ((tilde M).val.map (i p).op s)
  have hR' : (Spec (CommRingCat.of R)).ringCatSheaf.val.map (i p).op r =
      StructureSheaf.const R (num p) (den p) (V p) (fun _ h => he h) := hR
  rw [(tilde M).val.map_smul, hR', hM]
  try rw [hR]
  rw [const_smul (V p) (num p) (den p) q'.m q'.d he q'.unit_on]
  unfold sectionFraction
  rw [onSections_const, onSections_const]
  exact quotient_smul_fraction (G := G) a (V p) (num p) (den p) q'.m q'.d he q'.unit_on

end
end GLCAffineTildeQuotientSMul
