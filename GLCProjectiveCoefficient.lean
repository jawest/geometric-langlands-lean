import GLCProjectiveRelativeTwist

/-!
# Scalar extension between the split projective lines over two fields

Keep the coefficient endomorphism in Cartier.Relative unchanged. Here k
and K may differ. The two chart pushouts glue because the Laurent map
fixes X and its inverse. The pullback of each chart is the corresponding
chart. For K = k the new map agrees with the original endomorphism.
-/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.FieldChange
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open AlgebraicGeometry Polynomial TwoChart Sections
variable (k : Type u) [Field k] {K : Type u} [Field K] (φ : k →+* K)
local notation "Z" => model k
local notation "σ" => Spec.map (CommRingCat.ofHom φ)
local notation "a₀" => Spec.map (CommRingCat.ofHom (mapRingHom φ))
local notation "ι" i => chartMap k i

theorem polynomial_pushout :
    IsPushout (CommRingCat.ofHom (C : k →+* k[X])) (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (mapRingHom φ)) (CommRingCat.ofHom C) := by
  let c := CommRingCat.ofHom (C : k →+* k[X])
  let d := CommRingCat.ofHom (C : K →+* K[X])
  let f := CommRingCat.ofHom φ
  let a := CommRingCat.ofHom (mapRingHom φ)
  have w : c ≫ a = f ≫ d := CommRingCat.hom_ext (mapRingHom_comp_C φ)
  let desc (s : PushoutCocone c f) : CommRingCat.of K[X] ⟶ s.pt :=
    CommRingCat.ofHom (eval₂RingHom s.inr.hom (s.inl (X : k[X])))
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk w desc ?_ ?_ ?_)
  · intro s
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro x
      change eval₂ s.inr.hom (s.inl (X : k[X])) ((C x).map φ) = s.inl (C x)
      rw [map_C, eval₂_C]
      exact (CategoryTheory.congr_fun s.condition x).symm
    · change eval₂ s.inr.hom (s.inl (X : k[X])) (X.map φ) = s.inl (X : k[X])
      rw [map_X, eval₂_X]
  · intro s
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x => eval₂_C _ _
  · intro s m l r
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro x
      change m (C x) = eval₂ s.inr.hom (s.inl (X : k[X])) (C x)
      rw [eval₂_C]
      exact CategoryTheory.congr_fun r x
    · change m (X : K[X]) = eval₂ s.inr.hom (s.inl (X : k[X])) X
      have h : m (X.map φ) = s.inl (X : k[X]) := CategoryTheory.congr_fun l X
      rw [map_X] at h
      rwa [eval₂_X]

theorem affine_square : IsPullback a₀ (chartBase K) (chartBase k) σ :=
  isPullback_Spec_map_isPushout _ _ _ _ (polynomial_pushout k φ)

local notation "L₀" => LaurentPolynomial k
local notation "j" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing k i)))
open LaurentPolynomial (T)

def laurent : L₀ →+* LaurentPolynomial K :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp φ) (Relative.coordinateUnit K)

theorem laurent_C (x : k) :
    laurent k φ (LaurentPolynomial.C x) = LaurentPolynomial.C (φ x) :=
  LaurentPolynomial.eval₂_C _ _ _

theorem laurent_X : laurent k φ (T 1) = T 1 := by
  rw [laurent, LaurentPolynomial.eval₂_T, zpow_one]
  rfl

theorem laurent_inverse : laurent k φ (T (-1)) = T (-1) := by
  rw [laurent, LaurentPolynomial.eval₂_T, zpow_neg, zpow_one]
  rfl

theorem commute (i : Side.{u}) :
    (Forms.chartRing K i).toRingHom.comp (mapRingHom φ) =
      (laurent k φ).comp (Forms.chartRing k i).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro x
    change Forms.chartRing K i ((C x).map φ) = laurent k φ (Forms.chartRing k i (C x))
    rw [map_C]
    cases i <;> simp only [Forms.chartRing, AlgHom.comp_apply, toLaurentAlg_apply,
      toLaurent_C, AlgEquiv.coe_algHom, LaurentPolynomial.invert_C, laurent_C]
  · change Forms.chartRing K i (X.map φ) = laurent k φ (Forms.chartRing k i X)
    rw [map_X]
    cases i <;> simp only [Forms.chartRing, AlgHom.comp_apply, toLaurentAlg_apply,
      toLaurent_X, AlgEquiv.coe_algHom, LaurentPolynomial.invert_T, laurent_X, laurent_inverse]

theorem chart_coeff (i : Side.{u}) :
    Spec.map (CommRingCat.ofHom (Forms.chartRing K i).toRingHom) ≫ a₀ = Spec.map (CommRingCat.ofHom (laurent k φ)) ≫ (j i) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (commute k φ i))

local notation "b₀" => Spec.map (CommRingCat.ofHom (laurent k φ))
local notation "ι₁" i => chartMap K i
local notation "j₁" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing K i)))
local notation "l₀" => (j Side.zero) ≫ ι Side.zero

private theorem agree :
    pullback.fst (ι₁ Side.zero) (ι₁ Side.infinity) ≫ a₀ ≫ (ι Side.zero) =
      pullback.snd _ _ ≫ a₀ ≫ (ι Side.infinity) := by
  rw [← cancel_epi (Global.laurentSquare K).isoPullback.hom,
    IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc,
    ← Category.assoc, chart_coeff, ← Category.assoc (j₁ Side.infinity), chart_coeff,
    Category.assoc, Category.assoc, (Global.laurentSquare k).w]

private theorem compatible (i i' : Side.{u}) :
    pullback.fst (ι₁ i) (ι₁ i') ≫ a₀ ≫ (ι i) =
      pullback.snd _ _ ≫ a₀ ≫ (ι i') := by
  by_cases h : i = i'
  · subst i'
    rw [show pullback.fst (ι₁ i) (ι₁ i) = pullback.snd _ _ from
      (cancel_mono _).mp pullback.condition]
  cases i <;> cases i'
  · exact (h rfl).elim
  · exact agree k φ
  · rw [← cancel_epi (pullbackSymmetry (ι₁ Side.zero) (ι₁ Side.infinity)).hom,
      pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc]
    exact (agree k φ).symm
  · exact (h rfl).elim

def coefficients : model K ⟶ Z :=
  (cover K).glueMorphisms (fun i => a₀ ≫ (ι i)) (compatible k φ)

theorem chart_coefficients (i : Side.{u}) : (ι₁ i) ≫ coefficients k φ = a₀ ≫ (ι i) :=
  (cover K).ι_glueMorphisms (fun i => a₀ ≫ (ι i)) (compatible k φ) i

theorem common_coefficients : ((j₁ Side.zero) ≫ ι₁ Side.zero) ≫ coefficients k φ = b₀ ≫ (l₀) := by
  rw [Category.assoc, chart_coefficients, ← Category.assoc, chart_coeff, Category.assoc]

theorem over_base : coefficients k φ ≫ base k = base K ≫ σ := by
  apply (cover K).hom_ext
  intro i
  rw [cover_map, ← Category.assoc, chart_coefficients, Category.assoc, chartMap_base,
    ← Category.assoc, chartMap_base]
  exact (affine_square k φ).w

theorem punctured_preimage : a₀ ⁻¹ᵁ Overlap.punctured k = Overlap.punctured K := by
  refine (Direct.basic (mapRingHom φ) X).trans ?_
  change PrimeSpectrum.basicOpen (X.map φ) = _
  rw [map_X]

theorem preimage (i : Side.{u}) :
    coefficients k φ ⁻¹ᵁ (ι i).opensRange = (ι₁ i).opensRange := by
  ext x
  obtain ⟨s, y, rfl⟩ := chartMap_cover K x
  change y ∈ ((ι₁ s) ≫ coefficients k φ) ⁻¹ᵁ (ι i).opensRange ↔
    y ∈ (ι₁ s) ⁻¹ᵁ (ι₁ i).opensRange
  rw [chart_coefficients]
  by_cases h : s = i
  · subst s
    exact iff_of_true ⟨(a₀).base y, rfl⟩ ⟨y, rfl⟩
  change y ∈ a₀ ⁻¹ᵁ ((ι s) ⁻¹ᵁ (ι i).opensRange) ↔ _
  cases s <;> cases i
  · exact (h rfl).elim
  · rw [PowerCover.zero_inter, punctured_preimage, PowerCover.zero_inter]
  · rw [PowerCover.infinity_inter, punctured_preimage, PowerCover.infinity_inter]
  · exact (h rfl).elim

private theorem cartesian {S B : Scheme.{u}} (l : S ⟶ B) [IsOpenImmersion l]
    {T D : Scheme.{u}} (emb : T ⟶ D) [IsOpenImmersion emb]
    (a : T ⟶ S) (F : D ⟶ B) (e : emb ≫ F = a ≫ l)
    (h : F ⁻¹ᵁ l.opensRange = emb.opensRange) : IsPullback emb a F l := by
  have hr : Set.range (pullback.fst F l).base = Set.range emb.base :=
    congrArg (fun U : D.Opens => U.1)
      ((IsOpenImmersion.opensRange_pullback_fst_of_right l F).trans h)
  let t := IsOpenImmersion.isoOfRangeEq (pullback.fst F l) emb hr
  have ht : t.hom ≫ emb = pullback.fst F l := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  refine (IsPullback.of_hasPullback F l).of_iso t (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [ht]) ?_ (by simp) (by simp)
  simp only [Iso.refl_hom, Category.comp_id]
  rw [← cancel_mono l, Category.assoc, ← e, ← Category.assoc, ht, pullback.condition]

theorem chart_cartesian (i : Side.{u}) :
    IsPullback (chartMap K i) a₀ (coefficients k φ) (ι i) :=
  cartesian _ _ _ _ (chart_coefficients k φ i) (preimage k φ i)

theorem base_change :
    IsPullback (coefficients k φ) (base K) (base k) σ := by
  apply Relative.cover_pullback _ _ _ _ (over_base k φ) (cover k)
  intro i
  refine ⟨Spec (CommRingCat.of K[X]), chartMap K i, a₀, chart_cartesian k φ i, ?_⟩
  rw [cover_map, chartMap_base, chartMap_base]
  exact affine_square k φ

def split : model K ≅ pullback (base k) σ := (base_change k φ).isoPullback

theorem split_first : (split k φ).hom ≫ pullback.fst _ _ = coefficients k φ :=
  (base_change k φ).isoPullback_hom_fst

theorem split_second : (split k φ).hom ≫ pullback.snd _ _ = base K :=
  (base_change k φ).isoPullback_hom_snd

/-- Compatibility with the original self-base-change API, on the nose
as morphisms of schemes, by the two chart formulas. -/
theorem endomorphism (f : k →+* k) :
    coefficients k f = Relative.coefficients k f := by
  apply (cover k).hom_ext
  intro i
  rw [cover_map, chart_coefficients, Relative.chart_coefficients]

end
end GLC1.ProjectiveLine.Cartier.FieldChange
