import GLCProjectiveSourceSum

/-! Push the two-open row from the actual inverse-image opens. The intersections and all restriction maps agree definitionally. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Original
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open Augmentation Cohomology TopologicalSpace
variable {X Y : TopCat.{u}} (f : X ⟶ Y)
abbrev pre (U : Opens Y) := (Opens.map f).obj U
abbrev image (M : Ab X) := (direct f).obj M
abbrev send {M N : Ab X} (d : M ⟶ N) := (direct f).map d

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

def pairIso (M : Ab X) : (E).obj (R M).X₂ ≅ (S M).X₂ :=
  sumIso E (cut A M) (cut B M)

theorem pair_in (M : Ab X) :
    (E).map (R M).f ≫ (pairIso f U V M).hom = (S M).f := by
  unfold pairIso
  apply biprod.hom_ext
  · erw [Category.assoc, sum_fst, ← (E).map_comp]
    simp only [row, biprod.lift_fst]
    rfl
  · erw [Category.assoc, sum_snd, ← (E).map_comp]
    simp only [row, biprod.lift_snd]
    rfl

theorem pair_out (M : Ab X) :
    (pairIso f U V M).hom ≫ (S M).g = (E).map (R M).g := by
  simp only [pairIso, row, Preadditive.comp_sub, ← Category.assoc]
  erw [sum_fst, sum_snd, (E).map_sub, (E).map_comp, (E).map_comp]
  rfl

theorem pair_map :
    (pairIso f U V M).hom ≫ (s).τ₂ = (E).map (r).τ₂ ≫ (pairIso f U V N).hom := by
  unfold pairIso
  apply biprod.hom_ext
  · erw [Category.assoc, Category.assoc, sum_fst, ← (E).map_comp]
    simp only [rows, biprod.map_fst, ← Category.assoc]
    erw [sum_fst, (E).map_comp]
    rfl
  · erw [Category.assoc, Category.assoc, sum_snd, ← (E).map_comp]
    simp only [rows, biprod.map_snd, ← Category.assoc]
    erw [sum_snd, (E).map_comp]
    rfl

end
end GLC1.ProjectiveLine.Cartier.Original
