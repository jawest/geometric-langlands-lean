import GLCFreeSourceShiftedHom

/-!
# The shifts of the free source detect isomorphisms

This is the detecting half of the compact-generator test in Mathlib's
ordinary derived category. It does not assert compactness or a stable
Ind-completion.
-/

open CategoryTheory
open CategoryTheory.Category
open CategoryTheory.Limits
set_option warningAsError true

namespace GLCFoundations

variable (R : Type*) [CommRing R] [HasDerivedCategory (ModuleCat R)]

local notation "D" => DerivedCategory (ModuleCat R)

/-- Ordinary maps from the free source into an integer shift. -/
abbrev freeShiftedHom (n : ℤ) (X : D) := DerivedCategory.Q.obj (unitComplex R) ⟶ X⟦n⟧

/-- The test of an arrow by shifted maps from the free source. -/
noncomputable def freeShiftedPost {X Y : D} (f : X ⟶ Y) (n : ℤ) :
    freeShiftedHom R n X → freeShiftedHom R n Y :=
  fun a => a ≫ f⟦n⟧'

theorem freeShiftedPost_comp {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℤ) :
    freeShiftedPost R (f ≫ g) n = freeShiftedPost R g n ∘ freeShiftedPost R f n := by
  funext a
  simp [freeShiftedPost, Function.comp_def, assoc]

theorem freeShiftedPost_bijective_of_isIso {X Y : D} (f : X ⟶ Y) [IsIso f] (n : ℤ) :
    Function.Bijective (freeShiftedPost R f n) := by
  simpa [freeShiftedPost, Iso.homCongr] using
    ((Iso.refl (DerivedCategory.Q.obj (unitComplex R))).homCongr (asIso (f⟦n⟧'))).bijective

private theorem quasiIso_of_freeShiftedPost_map
    {G H : CochainComplex (ModuleCat R) ℤ} (f : G ⟶ H)
    (hf : ∀ n, Function.Bijective (freeShiftedPost R (DerivedCategory.Q.map f) n)) :
    QuasiIso f := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let eG := freeShiftedDerivedHomAddEquiv R G n
  let eH := freeShiftedDerivedHomAddEquiv R H n
  have h : (HomologicalComplex.homologyMap f n).hom ∘ eG =
      eH ∘ freeShiftedPost R (DerivedCategory.Q.map f) n := by
    funext a
    exact (freeShiftedDerivedHomAddEquiv_comp_map R n a f).symm
  exact (eG.bijective.of_comp_iff _).mp (h ▸ eH.bijective.comp (hf n))

private theorem isIso_of_freeShiftedPost_presented
    {G H : CochainComplex (ModuleCat R) ℤ} (f : DerivedCategory.Q.obj G ⟶ DerivedCategory.Q.obj H)
    (hf : ∀ n, Function.Bijective (freeShiftedPost R f n)) : IsIso f := by
  obtain ⟨J, g, s, hs, h⟩ := DerivedCategory.left_fac f
  haveI : IsIso (DerivedCategory.Q.map s) := hs
  have hc : f ≫ DerivedCategory.Q.map s = DerivedCategory.Q.map g := by
    rw [h, assoc, IsIso.inv_hom_id, comp_id]
  have hg (n : ℤ) : Function.Bijective (freeShiftedPost R (DerivedCategory.Q.map g) n) := by
    rw [← hc, freeShiftedPost_comp]
    exact (freeShiftedPost_bijective_of_isIso R (DerivedCategory.Q.map s) n).comp (hf n)
  haveI : QuasiIso g := quasiIso_of_freeShiftedPost_map R g hg
  rw [h]
  infer_instance

/-- All shifted maps from the free source jointly detect isomorphisms
in the ordinary derived category. -/
theorem isIso_iff_freeShiftedPost_bijective {X Y : D} (f : X ⟶ Y) :
    IsIso f ↔ ∀ n, Function.Bijective (freeShiftedPost R f n) := by
  constructor
  · intro h n
    letI := h
    exact freeShiftedPost_bijective_of_isIso R f n
  · intro hf
    letI := Localization.essSurj (DerivedCategory.Q (C := ModuleCat R))
      (HomologicalComplex.quasiIso (ModuleCat R) (ComplexShape.up ℤ))
    let eX := DerivedCategory.Q.objObjPreimageIso X
    let eY := DerivedCategory.Q.objObjPreimageIso Y
    let g := eX.hom ≫ f ≫ eY.inv
    have hg (n : ℤ) : Function.Bijective (freeShiftedPost R g n) := by
      rw [freeShiftedPost_comp, freeShiftedPost_comp]
      exact ((freeShiftedPost_bijective_of_isIso R eY.inv n).comp (hf n)).comp
        (freeShiftedPost_bijective_of_isIso R eX.hom n)
    haveI : IsIso g := isIso_of_freeShiftedPost_presented R g hg
    have h : f = eX.inv ≫ g ≫ eY.hom := by simp [g]
    rw [h]
    infer_instance

/-- An object with no nonzero maps from the free source into any shift
is zero. -/
theorem isZero_iff_freeShiftedHom_subsingleton (X : D) :
    IsZero X ↔ ∀ n, Subsingleton (freeShiftedHom R n X) := by
  constructor
  · intro h n
    exact ⟨fun _ _ => (Functor.map_isZero (shiftFunctor D n) h).eq_of_tgt _ _⟩
  · intro h
    rw [IsZero.iff_id_eq_zero]
    have hi : IsIso (0 : X ⟶ X) := (isIso_iff_freeShiftedPost_bijective R _).mpr (fun n => by
      letI := h n
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨a, Subsingleton.elim _ _⟩⟩)
    apply (cancel_epi (0 : X ⟶ X)).mp
    simp

end GLCFoundations
