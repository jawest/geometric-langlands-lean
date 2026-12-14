import GLCAffineTildeLocalQuotient

/-! Independence of local fraction presentations in the affine mapping property. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCAffineTildeLocalQuotient
namespace GLCAffineTildeQuotientOverlap
noncomputable section
universe u
variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R}
variable {G : (Spec (CommRingCat.of R)).Modules} (a : M ⟶ Global G)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

/-- A cross relation cleared by a third local unit forces equal quotient images. -/
theorem quotient_eq_of_cross (U : (Spec (CommRingCat.of R)).Opens) (m₁ m₂ : M)
    (d₁ d₂ t : R) (h₁ : U ≤ PrimeSpectrum.basicOpen d₁)
    (h₂ : U ≤ PrimeSpectrum.basicOpen d₂) (ht : U ≤ PrimeSpectrum.basicOpen t)
    (h : t • d₂ • m₁ = t • d₁ • m₂) :
    quotient (G := G) a U m₁ d₁ h₁ = quotient (G := G) a U m₂ d₂ h₂ := by
  refine (scalar_isUnit U d₂ h₂).smul_left_cancel.mp
    ((scalar_isUnit U d₁ h₁).smul_left_cancel.mp
      ((scalar_isUnit U t ht).smul_left_cancel.mp ?_))
  let r := StructureSheaf.toOpen R U d₁
  let s := StructureSheaf.toOpen R U d₂
  let c := StructureSheaf.toOpen R U t
  let q₁ := quotient (G := G) a U m₁ d₁ h₁
  let q₂ := quotient (G := G) a U m₂ d₂ h₂
  change c • r • s • q₁ = c • r • s • q₂
  calc
    _ = c • s • r • q₁ := by rw [← mul_smul r, mul_comm r s, mul_smul]
    _ = localNumerator (G := G) a U (t • d₂ • m₁) := by
      dsimp only [c, s, r, q₁]
      rw [scalar_quotient (G := G) a U m₁ d₁ h₁]
      simp only [localNumerator_smul]
    _ = localNumerator (G := G) a U (t • d₁ • m₂) := congrArg _ h
    _ = _ := by
      dsimp only [c, r, s, q₂]
      rw [scalar_quotient (G := G) a U m₂ d₂ h₂]
      simp only [localNumerator_smul]

/-- Equal fractions in all prime-localized fibers on an open have equal images
in every target module sheaf, without an assumption on its stalks or on finite generation. -/
theorem quotient_eq_of_fibers (U : (Spec (CommRingCat.of R)).Opens) (m₁ m₂ : M)
    (d₁ d₂ : R) (h₁ : U ≤ PrimeSpectrum.basicOpen d₁)
    (h₂ : U ≤ PrimeSpectrum.basicOpen d₂)
    (h : ∀ p : U,
      LocalizedModule.mk m₁ (⟨d₁, h₁ p.2⟩ : p.1.asIdeal.primeCompl) =
      LocalizedModule.mk m₂ (⟨d₂, h₂ p.2⟩ : p.1.asIdeal.primeCompl)) :
    quotient (G := G) a U m₁ d₁ h₁ = quotient (G := G) a U m₂ d₂ h₂ := by
  classical
  have hc (p : U) := LocalizedModule.mk_eq.mp (h p)
  choose t ht using hc
  let V (p : U) := U ⊓ PrimeSpectrum.basicOpen (t p : R)
  let i (p : U) : V p ⟶ U := homOfLE inf_le_left
  have hcover : U ≤ iSup V := fun p hp => Opens.mem_iSup.mpr
    ⟨⟨p, hp⟩, ⟨hp, (t ⟨p, hp⟩).2⟩⟩
  let G' := (SheafOfModules.toSheaf _).obj G
  refine TopCat.Sheaf.eq_of_locally_eq' G' V U i hcover _ _ (fun p => ?_)
  change G.val.map (i p).op (quotient (G := G) a U m₁ d₁ h₁) =
    G.val.map (i p).op (quotient (G := G) a U m₂ d₂ h₂)
  rw [quotient_res, quotient_res]
  exact quotient_eq_of_cross (G := G) a (V p) m₁ m₂ d₁ d₂ (t p) _ _ inf_le_right (ht p)

/-- Equality of actual tilde sections gives presentation independence on that open. -/
theorem quotient_eq_of_const (U : (Spec (CommRingCat.of R)).Opens) (m₁ m₂ : M)
    (d₁ d₂ : R) (h₁ : U ≤ PrimeSpectrum.basicOpen d₁)
    (h₂ : U ≤ PrimeSpectrum.basicOpen d₂)
    (h : Tilde.const M m₁ d₁ U (fun _ hp => h₁ hp) =
      Tilde.const M m₂ d₂ U (fun _ hp => h₂ hp)) :
    quotient (G := G) a U m₁ d₁ h₁ = quotient (G := G) a U m₂ d₂ h₂ := by
  apply quotient_eq_of_fibers
  intro p
  exact congrArg (fun s : M.tildeInModuleCat.obj (op U) => s.1 p) h

end
end GLCAffineTildeQuotientOverlap
