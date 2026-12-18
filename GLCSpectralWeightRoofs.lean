import GLCSpectralWeightCriterion

/-! # Uniform strict representatives in the ordinary localization of all weights -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}

/-- Inversion in the single category of strict families. -/
def familyQis (k : Type u) [Field k] : MorphismProperty (Family k) :=
  fun _ _ f => ∀ d, qis k (f d)

theorem inverts_family (k : Type u) [Field k] :
    (familyQis k).IsInvertedBy (localize k) := by
  intro X Y f h
  exact (isIso_pi_iff _).mpr fun d => (qis k).Q_inverts (f d) (h d)

variable {X Y : Family k}

theorem simultaneous_ht (f g : X ⟶ Y) (h : ∀ d, DGht (f d) (g d)) :
    (familyQis k).Q.map f = (familyQis k).Q.map g := by
  choose F hf hg using fun d => cylinder_map _ _ (h d)
  let T : Family k := fun d => cylinder (X d)
  let r : T ⟶ X := fun d => retractCyl (X d)
  let s (x : k) : X ⟶ T := fun d => side (X d) x
  have hr : familyQis k r := fun d => retract_qis (X d)
  haveI := (familyQis k).Q_inverts r hr
  have he : (familyQis k).Q.map (s 1) = (familyQis k).Q.map (s 0) := by
    apply (cancel_mono ((familyQis k).Q.map r)).mp
    rw [← (familyQis k).Q.map_comp,← (familyQis k).Q.map_comp]
    rfl
  have ef : s 1 ≫ (F : T ⟶ Y) = f := funext hf
  have eg : s 0 ≫ (F : T ⟶ Y) = g := funext hg
  rw [← ef,← eg,(familyQis k).Q.map_comp,(familyQis k).Q.map_comp,he]

theorem family_rep (hX : ∀ d, KSource (X d))
    (φ : (familyQis k).Q.obj X ⟶ (familyQis k).Q.obj Y) :
    ∃ f : X ⟶ Y, (familyQis k).Q.map f = φ := by
  let L := (familyQis k).Q
  let R : StructuredArrow (L.obj X) L → Prop :=
    fun a => ∃ f : X ⟶ a.right, L.map f = a.hom
  suffices ∀ a, R a from this (StructuredArrow.mk φ)
  apply Localization.induction_structuredArrow L (familyQis k) R
  · exact ⟨𝟙 _,L.map_id _⟩
  · rintro A B w ψ ⟨f,hf⟩
    change L.map f = ψ at hf
    exact ⟨f ≫ w,(L.map_comp f w).trans (by rw [hf]; rfl)⟩
  · rintro A B w hw ψ ⟨f,hf⟩
    change L.map f = ψ at hf
    choose g hg using fun d => (hX d).1 (w d) (hw d) (f d)
    refine ⟨g,?_⟩
    change L.map (g : X ⟶ A) = ψ ≫ (Localization.isoOfHom L (familyQis k) w hw).inv
    have e : L.map f = L.map ((g : X ⟶ A) ≫ w) := simultaneous_ht _ _ hg
    rw [← hf,e,L.map_comp,Category.assoc,← Localization.isoOfHom_hom L (familyQis k) w hw,
      Iso.hom_inv_id,Category.comp_id]

abbrev replaceAll (X : Family k) : Family k := fun i => replacement (X i)

def replaceArrow (X : Family k) : replaceAll X ⟶ X := fun i => replacementMap (X i)

theorem replaceAll_qis (X : Family k) : familyQis k (replaceArrow X) :=
  fun i => replacement_qis (X i)

theorem replaceAll_source (X : Family k) (d : ℤ) : KSource (replaceAll X d) :=
  replacement_source (X d)

end
end GLCSpectral.Weight
