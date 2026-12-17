import GLCSpectralPeriodObstruction

/-!
# Comparing the two ordinary localizations

The system including all finite-cone maps really kills finite
constructions. This follows directly from uniqueness of arrows in
the ordinary localization, without assuming a triangulated structure.
The comparison from the period localization is not faithful.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {X Y Z : DG k}

open CategoryTheory.Limits
universe v w
variable {D : Type v} [Category.{w} D] (W : MorphismProperty (DG k))
  (L : DG k ⥤ D) [L.IsLocalization W]

include W in
theorem localized_zero_iff (A : DG k) :
    IsZero (L.obj A) ↔ L.map (𝟙 A) = L.map (dgZero k A A) := by
  refine ⟨fun h => h.eq_of_src _ _,fun h => ?_⟩
  rw [L.map_id] at h
  let C := (Functor.const D).obj (L.obj A)
  let t : L ⋙ C ⟶ L ⋙ 𝟭 D := {
    app := fun B => L.map (dgZero k A B)
    naturality := by
      intro B E f
      change 𝟙 _ ≫ _ = _ ≫ L.map f
      rw [Category.id_comp,← L.map_comp]
      apply congrArg L.map
      exact Subtype.ext (LinearMap.ext (fun _ => (map_zero f.val).symm)) }
  let u : L ⋙ 𝟭 D ⟶ L ⋙ C := {
    app := fun B => L.map (dgZero k B A)
    naturality := by
      intro B E f
      change L.map f ≫ _ = _ ≫ 𝟙 _
      rw [Category.comp_id,← L.map_comp]
      rfl }
  letI : Localization.Lifting L W (L ⋙ C) C := ⟨Iso.refl _⟩
  letI : Localization.Lifting L W (L ⋙ 𝟭 D) (𝟭 D) := ⟨Iso.refl _⟩
  let p := Localization.liftNatTrans L W _ _ C (𝟭 D) t
  let q := Localization.liftNatTrans L W _ _ (𝟭 D) C u
  have hp : p.app (L.obj A) = 𝟙 (L.obj A) := by
    unfold p
    rw [Localization.liftNatTrans_app]
    change 𝟙 _ ≫ L.map (dgZero k A A) ≫ 𝟙 _ = _
    rw [Category.id_comp,Category.comp_id,h]
  have hq : q.app (L.obj A) = 𝟙 (L.obj A) := by
    unfold q
    rw [Localization.liftNatTrans_app]
    change 𝟙 _ ≫ L.map (dgZero k A A) ≫ 𝟙 _ = _
    rw [Category.id_comp,Category.comp_id,h]
  constructor
  · intro B
    refine ⟨⟨⟨p.app B⟩,fun f => ?_⟩⟩
    have e : 𝟙 (L.obj A) ≫ p.app B = p.app (L.obj A) ≫ f := p.naturality f
    rw [hp,Category.id_comp] at e
    exact (Category.id_comp f).symm.trans e.symm

  · intro B
    refine ⟨⟨⟨q.app B⟩,fun f => ?_⟩⟩
    have e : f ≫ q.app (L.obj A) = q.app B ≫ 𝟙 (L.obj A) := q.naturality f
    rw [hq,Category.comp_id] at e
    exact e.trans (Category.comp_id (q.app B))


variable (K : Type u) [Field K]
theorem cell_localized_zero (J : DG K ⥤ D) [J.IsLocalization (cellSystem K)]
    {A : DG K} (ha : FiniteConstruction A) : IsZero (J.obj A) := by
  let z := dgZero K A A
  haveI : IsIso (J.map z) :=
    Localization.inverts J (cellSystem K) _ (Or.inr (.cone z ha ha))
  apply (localized_zero_iff (cellSystem K) J A).mpr
  apply (cancel_mono (J.map z)).mp
  rw [J.map_id,Category.id_comp,← J.map_comp]
  rfl

theorem cell_inverts_period :
    (periodSystem K).IsInvertedBy (cellSystem K).Q := by
  intro A B f hf
  apply Localization.inverts (cellSystem K).Q (cellSystem K)
  rcases hf with hf|hf
  · exact Or.inl hf
  · cases hf
    exact Or.inr (periodCone_finite K)

def periodToCells : (periodSystem K).Localization ⥤ (cellSystem K).Localization :=
  Localization.lift (cellSystem K).Q (cell_inverts_period K) (periodSystem K).Q

def periodToCells_fac :
    (periodSystem K).Q ⋙ periodToCells K ≅ (cellSystem K).Q :=
  Localization.fac (cellSystem K).Q (cell_inverts_period K) (periodSystem K).Q

theorem periodToCells_not_faithful : ¬(periodToCells K).Faithful := by
  intro hf
  have hz := (cell_localized_zero K (cellSystem K).Q (A := regular K) .free).of_iso
    ((periodToCells_fac K).app (regular K))
  apply regular_survives K (periodSystem K).Q
  apply (periodToCells K).map_injective
  exact hz.eq_of_src _ _

end
end GLCSpectral
