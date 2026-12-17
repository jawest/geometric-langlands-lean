import GLCProjectiveCartierTotalRows

/-! A diagonal map with one exceptional index retracts onto its zero column and row. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
namespace GLC1.ProjectiveLine.Cartier.Pushed
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart
variable (k : Type u) [Field k]
local notation "Z" => model k

section
variable {C : Type*} [Category C] [Preadditive C] {A B M N : C}

/-- A vertical strong deformation retract onto two objects with zero map. -/
structure Retraction (A B : C) {M N : C} (d : M ⟶ N) where
  i : A ⟶ M
  j : B ⟶ N
  r : M ⟶ A
  s : N ⟶ B
  h : N ⟶ M
  ir : i ≫ r = 𝟙 _
  js : j ≫ s = 𝟙 _
  id_zero : i ≫ d = 0
  ds_zero : d ≫ s = 0
  dh : d ≫ h + r ≫ i = 𝟙 _
  hd : h ≫ d + s ≫ j = 𝟙 _
  jh : j ≫ h = 0
  hr : h ≫ r = 0

variable {p : ℕ} [NeZero p] {F G : Fin p → C} [HasBiproduct F] [HasBiproduct G]

private theorem apart (a : ∀ i, F i ⟶ G i) (ha : a 0 = 0) :
    biproduct.map a ≫ biproduct.π G 0 = 0 := by
  rw [biproduct.map_π, ha, Limits.comp_zero]

private theorem recover (a : ∀ i, F i ⟶ G i) (b : ∀ i, G i ⟶ F i)
    (ha : a 0 = 0) (hab : ∀ i : Fin p, i.val ≠ 0 → a i ≫ b i = 𝟙 _) :
    biproduct.map a ≫ biproduct.map b + biproduct.π F 0 ≫ biproduct.ι F 0 = 𝟙 _ := by
  apply biproduct.hom_ext'
  intro i
  rw [Preadditive.comp_add, biproduct.ι_map_assoc, biproduct.ι_map, Category.comp_id]
  by_cases hi : i = 0
  · subst i
    rw [ha, Limits.zero_comp, zero_add, biproduct.ι_π_self_assoc]
  · rw [← Category.assoc, hab i (fun h => hi (Fin.ext h)), Category.id_comp,
      biproduct.ι_π_assoc, dif_neg hi, Limits.zero_comp, add_zero]

def diagonal (d : M ⟶ N) (e : M ≅ ⨁ F) (f : N ≅ ⨁ G)
    (a : ∀ i, F i ⟶ G i) (b : ∀ i, G i ⟶ F i) (w : e.inv ≫ d ≫ f.hom = biproduct.map a)
    (ha : a 0 = 0) (hb : b 0 = 0)
    (hab : ∀ i : Fin p, i.val ≠ 0 → a i ≫ b i = 𝟙 _)
    (hba : ∀ i : Fin p, i.val ≠ 0 → b i ≫ a i = 𝟙 _) :
    Retraction (F 0) (G 0) d where
  i := biproduct.ι F 0 ≫ e.inv
  j := biproduct.ι G 0 ≫ f.inv
  r := e.hom ≫ biproduct.π F 0
  s := f.hom ≫ biproduct.π G 0
  h := f.hom ≫ biproduct.map b ≫ e.inv
  ir := by rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self]
  js := by rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self]
  id_zero := by
    rw [← cancel_mono f.hom, Category.assoc, Category.assoc, w, biproduct.ι_map,
      ha, Limits.zero_comp, Limits.zero_comp]
  ds_zero := by
    rw [← cancel_epi e.inv, ← Category.assoc d, ← Category.assoc, w, apart a ha,
      Limits.comp_zero]
  dh := by
    rw [← cancel_epi e.inv, Preadditive.comp_add, ← Category.assoc d,
      ← Category.assoc, w, Category.assoc e.hom, Iso.inv_hom_id_assoc, ← Category.assoc, ← Category.assoc,
      ← Preadditive.add_comp, recover a b ha hab, Category.id_comp, Category.comp_id]
  hd := by
    rw [← cancel_mono f.hom, Preadditive.add_comp]
    simp only [Category.assoc, w, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    rw [← Preadditive.comp_add, recover b a hb hba, Category.comp_id]
  jh := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_map_assoc, hb, Limits.zero_comp]
  hr := by
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, apart b hb, Limits.comp_zero]

end

end
end GLC1.ProjectiveLine.Cartier.Pushed
