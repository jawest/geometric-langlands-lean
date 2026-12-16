import GLCSpectralCylinder

/-!
# Maps from the exterior augmentation in the actual localization

The signed homotopy quotient on maps from P inverts quasi-isomorphisms.
Its lift detects equality in the localization by evaluation at the
identity. A cylinder proves the converse. Induction on localized arrows
out of P supplies representatives, including the inverse-arrow step.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
variable {k : Type u} [Field k] {X Y Z : DG k}

def resolvedRelation (A : DG k) : Setoid (resolved k ⟶ A) where
  r f g := homotopic A.M f.val g.val
  iseqv := by
    constructor
    · intro f
      exact (ht_iff f f).mpr ⟨0, by simp, by simp, by simp⟩
    · intro f g h
      obtain ⟨t, ht, ha, hd⟩ := (ht_iff f g).mp h
      refine (ht_iff g f).mpr ⟨-t, fun _ _ hx => Submodule.neg_mem _ (ht _ _ hx),
        fun x => by simp [ha], fun x => ?_⟩
      simp only [LinearMap.neg_apply, map_neg]
      rw [← neg_add, hd, neg_sub]
    · intro f g l h h'
      obtain ⟨t, ht, ha, hd⟩ := (ht_iff f g).mp h
      obtain ⟨s, hs, hb, he⟩ := (ht_iff g l).mp h'
      refine (ht_iff f l).mpr ⟨t+s, fun _ _ hx => Submodule.add_mem _ (ht _ _ hx) (hs _ _ hx),
        fun x => by simp [ha, hb]; abel, fun x => ?_⟩
      simp only [LinearMap.add_apply, map_add]
      rw [add_add_add_comm, hd, he, sub_add_sub_cancel]

theorem post_homotopic (w : X ⟶ Y) (f g : resolved k ⟶ X)
    (e : homotopic X.M f.val g.val) : homotopic Y.M (f ≫ w).val (g ≫ w).val := by
  obtain ⟨t, ht, ha, hd⟩ := (ht_iff f g).mp e
  refine (ht_iff _ _).mpr ⟨w.val.comp t, fun _ _ hx => w.property.1 _ _ (ht _ _ hx),
    fun x => by simp [ha, w.property.2.1], fun x => ?_⟩
  change Y.M.diff (w.val (t x)) + w.val (t (d k x)) = w.val (f.val x) - w.val (g.val x)
  rw [← w.property.2.2, ← map_add, hd, map_sub]

def resolvedHom (K : Type u) [Field K] : DG K ⥤ Type u where
  obj A := Quotient (resolvedRelation A)
  map w := Quotient.map (fun f => f ≫ w) (fun f g h => post_homotopic w f g h)
  map_id _ := by funext x; induction x using Quotient.inductionOn; rfl
  map_comp _ _ := by funext x; induction x using Quotient.inductionOn; rfl

theorem resolved_inverts (K : Type u) [Field K] : (qis K).IsInvertedBy (resolvedHom K) := by
  intro A B w hw
  apply (isIso_iff_bijective _).mpr
  constructor
  · rintro ⟨f⟩ ⟨g⟩ h
    exact Quotient.sound (reflect_qis w hw f g (Quotient.exact h))
  · rintro ⟨f⟩
    obtain ⟨g, hg⟩ := lift_qis w hw f
    exact ⟨Quotient.mk (resolvedRelation A) g, (Quotient.sound (s := resolvedRelation B) hg).symm⟩

universe v w
variable {D : Type v} [Category.{w} D] (L : DG k ⥤ D) [L.IsLocalization (qis k)]

theorem map_ht (f g : Y ⟶ X) (e : DGht f g) :
    L.map f = L.map g := by
  obtain ⟨F, rfl, rfl⟩ := cylinder_map f g e
  haveI := Localization.inverts L (qis k) _ (retract_qis Y)
  have h : L.map (side Y 1) = L.map (side Y 0) := by
    apply (cancel_mono (L.map (retractCyl Y))).mp
    rw [← L.map_comp, ← L.map_comp]
    rfl
  rw [L.map_comp, L.map_comp, h]

theorem map_of_homotopic (f g : resolved k ⟶ X) (e : homotopic X.M f.val g.val) :
    L.map f = L.map g := map_ht L f g ((ht_iff f g).mp e)

theorem map_eq_iff (f g : resolved k ⟶ X) :
    L.map f = L.map g ↔ homotopic X.M f.val g.val := by
  refine ⟨fun h => ?_, map_of_homotopic L f g⟩
  let e := Localization.fac (resolvedHom k) (resolved_inverts k) L
  have he : (resolvedHom k).map f = (resolvedHom k).map g := by
    apply (cancel_epi (e.hom.app (resolved k))).mp
    rw [← e.hom.naturality, ← e.hom.naturality, Functor.comp_map, Functor.comp_map, h]
  exact Quotient.exact (s := resolvedRelation X) (a := f) (b := g)
    (congrFun he (Quotient.mk (resolvedRelation (resolved k)) (𝟙 _)))

def lifts (A : DG k) : Prop := ∀ {B C : DG k} (u : B ⟶ C), qis k u →
    ∀ f : A ⟶ C, ∃ g : A ⟶ B, DGht f (g ≫ u)

theorem strict_rep {A : DG k} (hA : lifts A) (φ : L.obj A ⟶ L.obj X) :
    ∃ f : A ⟶ X, L.map f = φ := by
  let R : StructuredArrow (L.obj A) L → Prop :=
    fun a => ∃ f : A ⟶ a.right, L.map f = a.hom
  suffices ∀ a, R a from this (StructuredArrow.mk φ)
  apply Localization.induction_structuredArrow L (qis k) R
  · exact ⟨𝟙 _, L.map_id _⟩
  · rintro A B u ψ ⟨f,hf⟩
    change L.map f = ψ at hf
    exact ⟨f ≫ u, (L.map_comp f u).trans (by rw [hf]; rfl)⟩
  · rintro A B u hu ψ ⟨f,hf⟩
    change L.map f = ψ at hf
    obtain ⟨g,hg⟩ := hA u hu f
    refine ⟨g, ?_⟩
    change L.map g = ψ ≫ (Localization.isoOfHom L (qis k) u hu).inv
    rw [← hf, map_ht L f (g ≫ u) hg, L.map_comp, Category.assoc,
      ← Localization.isoOfHom_hom L (qis k) u hu, Iso.hom_inv_id, Category.comp_id]

theorem representative (φ : L.obj (resolved k) ⟶ L.obj X) :
    ∃ f : resolved k ⟶ X, L.map f = φ := by
  apply strict_rep L _ φ
  intro A B w hw f
  obtain ⟨g,hg⟩ := lift_qis w hw f
  exact ⟨g, (ht_iff _ _).mp hg⟩

/-- Hom from the resolution, with the forward map induced by L itself. -/
def resolvedEquiv (A : DG k) :
    Quotient (resolvedRelation A) ≃ (L.obj (resolved k) ⟶ L.obj A) :=
  Equiv.ofBijective (Quotient.lift (fun f => L.map f) (fun f g => map_of_homotopic L f g)) (by
    constructor
    · rintro ⟨f⟩ ⟨g⟩ h
      exact Quotient.sound ((map_eq_iff L f g).mp h)
    · intro φ
      obtain ⟨f, hf⟩ := representative L φ
      exact ⟨Quotient.mk _ f, hf⟩)

/-- Hom from k itself, via the inverse of the localized augmentation. -/
def derivedEquiv (A : DG k) :
    Quotient (resolvedRelation A) ≃ (L.obj (point k 0) ⟶ L.obj A) :=
  (resolvedEquiv L A).trans
    (Iso.homCongr (Localization.isoOfHom L (qis k) _ (augmentation_qis k)) (Iso.refl _))

theorem derivedEquiv_mk (f : resolved k ⟶ X) :
    derivedEquiv L X (Quotient.mk _ f) =
      (Localization.isoOfHom L (qis k) _ (augmentation_qis k)).inv ≫ L.map f := by
  change _ ≫ L.map f ≫ 𝟙 _ = _
  rw [Category.comp_id]

theorem derived_naturality (f : resolved k ⟶ X) (g : X ⟶ Y) :
    derivedEquiv L Y (Quotient.mk _ (f ≫ g)) =
      derivedEquiv L X (Quotient.mk _ f) ≫ L.map g := by
  rw [derivedEquiv_mk, derivedEquiv_mk, L.map_comp, Category.assoc]

end
end GLCSpectral
