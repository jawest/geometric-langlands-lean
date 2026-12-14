import GLCAffineTildeQuotientGluing

/-! Additivity of the affine gluing assignment. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCAffineTildeLocalQuotient GLCAffineTildeQuotientGluing
namespace GLCAffineTildeQuotientAdd
noncomputable section
universe u
variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R}
variable {G : (Spec (CommRingCat.of R)).Modules} (a : M ⟶ Global G)
local notation "O" => Opens (PrimeSpectrum.Top R)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

theorem denom_mul {U : O} {d e : R} (hd : U ≤ PrimeSpectrum.basicOpen d)
    (he : U ≤ PrimeSpectrum.basicOpen e) : U ≤ PrimeSpectrum.basicOpen (d * e) :=
  fun p hp => p.asIdeal.primeCompl.mul_mem (hd hp) (he hp)

theorem const_add (U : O) (m n : M) (d e : R) (hd : U ≤ PrimeSpectrum.basicOpen d)
    (he : U ≤ PrimeSpectrum.basicOpen e) :
    Tilde.const M m d U (fun _ h => hd h) + Tilde.const M n e U (fun _ h => he h) =
      Tilde.const M (e • m + d • n) (d * e) U (fun _ h => denom_mul hd he h) := by
  apply Subtype.eq
  funext p
  change LocalizedModule.mk m (⟨d, hd p.2⟩ : p.1.asIdeal.primeCompl) +
    LocalizedModule.mk n (⟨e, he p.2⟩ : p.1.asIdeal.primeCompl) =
    LocalizedModule.mk (e • m + d • n) (⟨d * e, denom_mul hd he p.2⟩ : p.1.asIdeal.primeCompl)
  exact LocalizedModule.mk_add_mk

theorem localNumerator_add (U : O) (m n : M) :
    localNumerator (G := G) a U (m + n) =
      localNumerator (G := G) a U m + localNumerator (G := G) a U n := by
  unfold localNumerator
  rw [map_add, map_add]

theorem quotient_add (U : O) (m n : M) (d e : R) (hd : U ≤ PrimeSpectrum.basicOpen d)
    (he : U ≤ PrimeSpectrum.basicOpen e) :
    quotient (G := G) a U (e • m + d • n) (d * e) (denom_mul hd he) =
      quotient (G := G) a U m d hd + quotient (G := G) a U n e he := by
  apply (quotient_eq_iff (G := G) a U _ _ _ _).2
  let k := StructureSheaf.toOpen R U
  change _ = k (d * e) • (quotient (G := G) a U m d hd + quotient (G := G) a U n e he)
  rw [localNumerator_add, localNumerator_smul, localNumerator_smul, map_mul, smul_add]
  congr 1
  · change k e • localNumerator (G := G) a U m = (k d * k e) • quotient (G := G) a U m d hd
    rw [mul_comm (k d) (k e), mul_smul]
    exact congrArg (fun x => k e • x) (scalar_quotient (G := G) a U m d hd).symm
  · change k d • localNumerator (G := G) a U n = (k d * k e) • quotient (G := G) a U n e he
    rw [mul_smul]
    exact congrArg (fun x => k d • x) (scalar_quotient (G := G) a U n e he).symm

/-- The glued affine assignment preserves addition on every open. -/
theorem onSections_add {U : O} (s t : M.tildeInModuleCat.obj (op U)) :
    onSections (G := G) a (s + t) = onSections (G := G) a s + onSections (G := G) a t := by
  classical
  let I := Chart (M := M) s × Chart (M := M) t
  let V (q : I) := q.1.V ⊓ q.2.V
  let i (q : I) : V q ⟶ U := Opens.infLELeft q.1.V q.2.V ≫ q.1.i
  have hc : U ≤ iSup V := by
    intro p hp
    obtain ⟨q, hq⟩ := Opens.mem_iSup.mp (chart_cover s hp)
    obtain ⟨r, hr⟩ := Opens.mem_iSup.mp (chart_cover t hp)
    exact Opens.mem_iSup.mpr ⟨(q, r), ⟨hq, hr⟩⟩
  let H := (SheafOfModules.toSheaf _).obj G
  refine TopCat.Sheaf.eq_of_locally_eq' H V U i hc _ _ (fun q => ?_)
  let q₁ := q.1.shrink (Opens.infLELeft q.1.V q.2.V)
  let q₂ := q.2.shrink (Opens.infLERight q.1.V q.2.V)
  have hs : Tilde.const M q₁.m q₁.d (V q) (fun _ h => q₁.unit_on h) =
      M.tildeInModuleCat.map (i q).op s := q₁.eq_fraction
  have ht : Tilde.const M q₂.m q₂.d (V q) (fun _ h => q₂.unit_on h) =
      M.tildeInModuleCat.map (i q).op t := by
    have hi : q₂.i = i q := Subsingleton.elim _ _
    exact q₂.eq_fraction.trans (congrArg (fun j => M.tildeInModuleCat.map j.op t) hi)
  change G.val.map (i q).op (onSections (G := G) a (s + t)) =
    G.val.map (i q).op (onSections (G := G) a s + onSections (G := G) a t)
  rw [map_add, onSections_res, onSections_res, onSections_res, map_add, ← hs, ← ht]
  rw [const_add, onSections_const, onSections_const, onSections_const]
  exact quotient_add (G := G) a (V q) q₁.m q₂.m q₁.d q₂.d q₁.unit_on q₂.unit_on

end
end GLCAffineTildeQuotientAdd
