import GLCSpectralWeightRoofs

/-! # Localization commutes with this infinite product via simultaneous replacements -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}

def compare (k : Type u) [Field k] : (familyQis k).Localization ⥤ Derived k :=
  Localization.Construction.lift (localize k) (inverts_family k)

variable {X Y : Family k}

theorem compare_map (f : X ⟶ Y) :
    (compare k).map ((familyQis k).Q.map f) = (localize k).map f := by
  exact composePath_toPath ((localize k).map f)

theorem compare_surj (f : (localize k).obj X ⟶ (localize k).obj Y) :
    ∃ φ : (familyQis k).Q.obj X ⟶ (familyQis k).Q.obj Y, (compare k).map φ = f := by
  haveI := (familyQis k).Q_inverts (replaceArrow X) (replaceAll_qis X)
  let u := (familyQis k).Q.map (replaceArrow X)
  let t := (localize k).map (replaceArrow X) ≫ f
  choose g hg using fun d =>
    strict_rep (qis k).Q (replaceAll_source X d).1 (X := Y d) (t d)
  have e : (localize k).map (g : replaceAll X ⟶ Y) = t := funext hg
  refine ⟨inv u ≫ (familyQis k).Q.map (g : replaceAll X ⟶ Y),?_⟩
  apply (cancel_epi ((compare k).map u)).mp
  rw [← (compare k).map_comp,IsIso.hom_inv_id_assoc,compare_map,e]
  exact congrArg (fun a => a ≫ f) (compare_map (replaceArrow X)).symm

theorem compare_inj (f g : (familyQis k).Q.obj X ⟶ (familyQis k).Q.obj Y)
    (h : (compare k).map f = (compare k).map g) : f = g := by
  let u := (familyQis k).Q.map (replaceArrow X)
  haveI : IsIso u := (familyQis k).Q_inverts _ (replaceAll_qis X)
  apply (cancel_epi u).mp
  have e : (compare k).map (u ≫ f) = (compare k).map (u ≫ g) := by
    rw [(compare k).map_comp,(compare k).map_comp,h]
  obtain ⟨a,ha⟩ := family_rep (replaceAll_source X) (u ≫ f)
  obtain ⟨b,hb⟩ := family_rep (replaceAll_source X) (u ≫ g)
  rw [← ha,← hb,compare_map,compare_map] at e
  rw [← ha,← hb]
  exact simultaneous_ht _ _ (fun d =>
    source_detect (qis k).Q (replaceAll_source X d) (a d) (b d) (congrFun e d))

theorem compare_equivalence (k : Type u) [Field k] : (compare k).IsEquivalence where
  faithful := ⟨by
    intro X Y
    obtain ⟨A,rfl⟩ := (Localization.Construction.objEquiv (familyQis k)).surjective X
    obtain ⟨B,rfl⟩ := (Localization.Construction.objEquiv (familyQis k)).surjective Y
    exact compare_inj (X := A) (Y := B)⟩
  full := ⟨by
    intro X Y
    obtain ⟨A,rfl⟩ := (Localization.Construction.objEquiv (familyQis k)).surjective X
    obtain ⟨B,rfl⟩ := (Localization.Construction.objEquiv (familyQis k)).surjective Y
    exact compare_surj (X := A) (Y := B)⟩
  essSurj := CategoryTheory.Functor.essSurj_of_surj (by
    intro X
    obtain ⟨A,rfl⟩ := strict_presentation X
    exact ⟨(familyQis k).Q.obj A,rfl⟩)

instance family_localization (k : Type u) [Field k] :
    (localize k).IsLocalization (familyQis k) where
  inverts := inverts_family k
  isEquivalence := compare_equivalence k

end
end GLCSpectral.Weight
