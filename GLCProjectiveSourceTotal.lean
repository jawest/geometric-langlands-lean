import GLCProjectiveSourceRows

/-! Transport the signed total and its augmentation, including the cross term in degree one. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Original
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open Augmentation Cohomology TopologicalSpace
open scoped ZeroObject
variable {X Y : TopCat.{u}} (f : X ⟶ Y) (U V : Opens Y)
local notation "E" => direct f
local notation "A" => pre f U
local notation "B" => pre f V
variable {M N : Ab X} (d : M ⟶ N)
local notation "R" M => row A B M
local notation "S" M => row U V (image f M)
local notation "r" => rows A B d
local notation "s" => rows U V (send f d)

def middle : (E).obj (total r).X₂ ≅ (total s).X₂ :=
  sumIso E (R M).X₃ (R N).X₂ ≪≫ biprod.mapIso (Iso.refl _) (pairIso f U V N)

theorem middle_fst :
    (middle f U V d).hom ≫ biprod.fst = (E).map biprod.fst := by
  rw [middle, Iso.trans_hom, Category.assoc]
  erw [biprod.map_fst, Iso.refl_hom, Category.comp_id, sum_fst]

theorem middle_snd :
    (middle f U V d).hom ≫ biprod.snd = (E).map biprod.snd ≫ (pairIso f U V N).hom := by
  rw [middle, Iso.trans_hom, Category.assoc]
  erw [biprod.map_snd, ← Category.assoc, sum_snd]

def totalIso : (total r).map E ≅ total s :=
  ShortComplex.isoMk (pairIso f U V M) (middle f U V d) (Iso.refl _) (by
    change _ ≫ (total s).f = (E).map (total r).f ≫ _
    apply biprod.hom_ext
    · rw [Category.assoc, Category.assoc, middle_fst, ← (E).map_comp]
      simp only [total, biprod.lift_fst]
      exact pair_out f U V M
    · rw [Category.assoc, Category.assoc, middle_snd, ← Category.assoc ((E).map _),
        ← (E).map_comp]
      simp only [total, biprod.lift_snd]
      exact pair_map f U V d) (by
    change _ ≫ (total s).g = (E).map (total r).g ≫ 𝟙 _
    rw [Category.comp_id]
    simp only [total, Preadditive.comp_sub, ← Category.assoc]
    erw [(E).map_sub]
    apply congrArg₂ (· - ·)
    · erw [middle_snd f U V d, Category.assoc, pair_out f U V N, (E).map_comp]
    · erw [middle_fst f U V d, (E).map_comp]
      rfl)

def inputIso : (input r).map E ≅ input s :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (((E).map_isZero (isZero_zero _)).iso (isZero_zero _))
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl)
    (by exact (isZero_zero _).eq_of_tgt _ _)

theorem short_square :
    (inputIso f U V d).hom ≫ includeRows s =
      (E).mapShortComplex.map (includeRows r) ≫ (totalIso f U V d).hom := by
  apply ShortComplex.hom_ext
  · exact (Category.id_comp _).trans (pair_in f U V M).symm
  · change 𝟙 _ ≫ (S N).f ≫ biprod.inr = (E).map ((R N).f ≫ biprod.inr) ≫ (middle f U V d).hom
    rw [Category.id_comp]
    apply biprod.hom_ext
    · rw [Category.assoc, Category.assoc, middle_fst f U V d, ← (E).map_comp,
        Category.assoc, biprod.inr_fst, biprod.inr_fst, Limits.comp_zero, Limits.comp_zero, (E).map_zero]
    · rw [Category.assoc, Category.assoc, middle_snd f U V d, ← Category.assoc ((E).map _),
        ← (E).map_comp, Category.assoc, biprod.inr_snd, biprod.inr_snd, Category.comp_id, Category.comp_id]
      exact (pair_in f U V N).symm
  · exact ((E).map_isZero (isZero_zero _)).eq_of_src _ _

end
end GLC1.ProjectiveLine.Cartier.Original
