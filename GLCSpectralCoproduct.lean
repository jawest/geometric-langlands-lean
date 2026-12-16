import GLCSpectralFamily
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Localization preserves the countable sum of shifted augmentations

Resolve the summands and their sum compatibly. Existence uses strict
representatives on each summand. Uniqueness uses strict representatives
on the whole source and the componentwise homotopies.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
variable {k : Type u} [Field k] {X Y Z : DG k}

open CategoryTheory.Limits
universe v w
variable {D : Type v} [Category.{w} D] (L : DG k ⥤ D) [L.IsLocalization (qis k)]

theorem family_local_ext (f g : L.obj (familyP k) ⟶ L.obj X)
    (h : ∀ n, L.map (familyIn k n) ≫ f = L.map (familyIn k n) ≫ g) : f = g := by
  obtain ⟨a,rfl⟩ := strict_rep L (family_lifts k) f
  obtain ⟨b,rfl⟩ := strict_rep L (family_lifts k) g
  apply map_ht L _ _ (family_ht _ _ ?_)
  intro n
  apply shifted_detect L
  rw [L.map_comp, L.map_comp, h]

omit [L.IsLocalization (qis k)] in
theorem local_square (n : ℕ) :
    L.map (familyIn k n) ≫ L.map (familyAug k) =
      L.map (shiftedAug k n) ≫ L.map (pointIn k n) := by
  rw [← L.map_comp, ← L.map_comp, family_square]

theorem points_ext {B : D} (f g : L.obj (points k) ⟶ B)
    (h : ∀ n, L.map (pointIn k n) ≫ f = L.map (pointIn k n) ≫ g) : f = g := by
  haveI := Localization.essSurj L (qis k)
  let e := L.objObjPreimageIso B
  haveI := Localization.inverts L (qis k) _ (family_qis k)
  apply (cancel_mono e.inv).mp
  apply (cancel_epi (L.map (familyAug k))).mp
  apply family_local_ext L
  intro n
  rw [← Category.assoc, ← Category.assoc (L.map (familyIn k n)), local_square,
    Category.assoc, Category.assoc, ← Category.assoc (L.map (pointIn k n)), h, Category.assoc]

theorem points_desc {B : D} (f : ∀ n, L.obj (point k n) ⟶ B) :
    ∃ u : L.obj (points k) ⟶ B, ∀ n, L.map (pointIn k n) ≫ u = f n := by
  haveI := Localization.essSurj L (qis k)
  let e := L.objObjPreimageIso B
  choose g hg using fun n => strict_rep L (shifted_lifts k n)
    (L.map (shiftedAug k n) ≫ f n ≫ e.inv)
  haveI := Localization.inverts L (qis k) _ (family_qis k)
  refine ⟨inv (L.map (familyAug k)) ≫ L.map (familyDesc g) ≫ e.hom, fun n => ?_⟩
  haveI := Localization.inverts L (qis k) _ (shiftedAug_qis k n)
  apply (cancel_epi (L.map (shiftedAug k n))).mp
  rw [← Category.assoc, ← local_square, Category.assoc, IsIso.hom_inv_id_assoc,
    ← L.map_comp_assoc, family_fac, hg, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

def points_colimit :
    IsColimit (Cofan.mk (L.obj (points k)) (fun n => L.map (pointIn k n))) := by
  let h (t : Cofan (fun n => L.obj (point k n))) := points_desc L t.inj
  exact mkCofanColimit _ (fun t => (h t).choose)
    (fun t n => (h t).choose_spec n) (fun t m hm => points_ext L m _
      (fun n => (hm n).trans ((h t).choose_spec n).symm))

end
end GLCSpectral
