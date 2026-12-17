import GLCProjectiveCartierFreeBasis

/-! Cartesian squares on the two standard opens and their Laurent intersection. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback
namespace GLC1.ProjectiveLine.Cartier.PowerCover
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart Direct
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ) [NeZero p]
local notation "L₀" => LaurentPolynomial k
local notation "P" => AlgHom.toRingHom (expand k p)
local notation "Q" => AlgHom.toRingHom (stretch k p)
local notation "W" => Spec (CommRingCat.of L₀)
local notation "A" => Spec (CommRingCat.of k[X])
local notation "Z" => model k
local notation "ι" i => chartMap k i
local notation "j" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing k i)))
local notation "a₀" => Spec.map (CommRingCat.ofHom P)
local notation "b₀" => Spec.map (CommRingCat.ofHom Q)

private theorem range_fst {S B C D : Scheme.{u}} {l : S ⟶ B} {r : S ⟶ C}
    {f : B ⟶ D} {g : C ⟶ D} [IsOpenImmersion g] (h : IsPullback l r f g) :
    ∃ _ : IsOpenImmersion l, l.opensRange = f ⁻¹ᵁ g.opensRange := by
  rw [← h.isoPullback_hom_fst]
  exact ⟨inferInstance, (Scheme.Hom.opensRange_comp_of_isIso _ _).trans
    (IsOpenImmersion.opensRange_pullback_fst_of_right g f)⟩

theorem zero_inter : (ι Side.zero) ⁻¹ᵁ (ι Side.infinity).opensRange =
    Overlap.punctured k :=
  (range_fst (TwoChart.isPullback k)).choose_spec.symm.trans (Scheme.Opens.opensRange_ι _)

theorem infinity_inter : (ι Side.infinity) ⁻¹ᵁ (ι Side.zero).opensRange =
    Overlap.punctured k :=
  (range_fst (TwoChart.isPullback k).flip).choose_spec.symm.trans
    ((Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Scheme.Opens.opensRange_ι _))

theorem punctured_preimage : a₀ ⁻¹ᵁ Overlap.punctured k = Overlap.punctured k := by
  refine (Direct.basic P X).trans ?_
  change PrimeSpectrum.basicOpen (expand k p X) = _
  rw [expand_X, PrimeSpectrum.basicOpen_pow _ _ (NeZero.pos p)]

theorem chart_preimage (i : Side.{u}) :
    Global.power k p ⁻¹ᵁ (ι i).opensRange = (ι i).opensRange := by
  ext x
  obtain ⟨s, y, rfl⟩ := chartMap_cover k x
  change y ∈ ((ι s) ≫ Global.power k p) ⁻¹ᵁ (ι i).opensRange ↔
    y ∈ (ι s) ⁻¹ᵁ (ι i).opensRange
  rw [Global.chart_power]
  by_cases h : s = i
  · subst s
    exact iff_of_true ⟨(a₀).base y, rfl⟩ ⟨y, rfl⟩
  change y ∈ a₀ ⁻¹ᵁ ((ι s) ⁻¹ᵁ (ι i).opensRange) ↔ _
  cases s <;> cases i
  · exact (h rfl).elim
  · rw [zero_inter, punctured_preimage]
  · rw [infinity_inter, punctured_preimage]
  · exact (h rfl).elim

theorem laurent_open (i : Side.{u}) : IsOpenImmersion (j i) := by
  cases i
  · exact (range_fst (Global.laurentSquare k)).choose
  · exact (range_fst (Global.laurentSquare k).flip).choose

attribute [local instance] laurent_open

theorem laurent_range (i : Side.{u}) : (j i).opensRange = Overlap.punctured k := by
  cases i
  · exact (range_fst (Global.laurentSquare k)).choose_spec.trans (zero_inter k)
  · exact (range_fst (Global.laurentSquare k).flip).choose_spec.trans (infinity_inter k)

private theorem cartesian {S B : Scheme.{u}} (l : S ⟶ B) [IsOpenImmersion l]
    (a : S ⟶ S) (F : B ⟶ B) (e : l ≫ F = a ≫ l)
    (h : F ⁻¹ᵁ l.opensRange = l.opensRange) : IsPullback l a F l := by
  have hr : Set.range (pullback.fst F l).base = Set.range l.base :=
    congrArg (fun U : B.Opens => U.1)
      ((IsOpenImmersion.opensRange_pullback_fst_of_right l F).trans h)
  let t := IsOpenImmersion.isoOfRangeEq (pullback.fst F l) l hr
  have ht : t.hom ≫ l = pullback.fst F l := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  refine (IsPullback.of_hasPullback F l).of_iso t (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [ht]) ?_ (by simp) (by simp)
  simp only [Iso.refl_hom, Category.comp_id]
  rw [← cancel_mono l, Category.assoc, ← e, ← Category.assoc, ht, pullback.condition]

theorem chart_square (i : Side.{u}) :
    IsPullback (ι i) a₀ (Global.power k p) (ι i) :=
  cartesian _ _ _ (Global.chart_power k p i) (chart_preimage k p i)

theorem overlap_square (i : Side.{u}) :
    IsPullback (j i) b₀ a₀ (j i) :=
  cartesian _ _ _ (Global.chart_stretch k p i) (by rw [laurent_range, punctured_preimage])

end
end GLC1.ProjectiveLine.Cartier.PowerCover
