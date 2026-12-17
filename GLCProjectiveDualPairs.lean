import GLCProjectiveEffectiveMaps

/-! Changing both chart modules and the common module by compatible sheaf isomorphisms induces an isomorphism of their matching-pair sheaves. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.DualForms
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective KaehlerDifferential
open LaurentPolynomial (T)

variable {Y : Scheme.{u}} {F F' : Side.{u} → Y.Modules} {G G' : Y.Modules}
    (a : ∀ i, F i ⟶ G) (b : ∀ i, F' i ⟶ G') (e : ∀ i, F i ≅ F' i) (g : G ≅ G')
    (h : ∀ i, (e i).hom ≫ b i = a i ≫ g.hom)
include h

def forward : pairs a ⟶ pairs b :=
  pullback.lift (pr a Side.zero ≫ (e _).hom) (pr a Side.infinity ≫ (e _).hom)
    (by rw [Category.assoc, Category.assoc, h, h, ← Category.assoc, (pb a).w, Category.assoc])

theorem forward_pr (i : Side.{u}) :
    forward a b e g h ≫ pr b i = pr a i ≫ (e i).hom := by
  cases i
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

theorem backward_square (i : Side.{u}) : (e i).inv ≫ a i = b i ≫ g.inv := by
  apply (cancel_mono g.hom).mp
  rw [Category.assoc, Category.assoc, ← h, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

def pairsIso : pairs a ≅ pairs b where
  hom := forward a b e g h
  inv := forward b a (fun i => (e i).symm) g.symm (backward_square a b e g h)
  hom_inv_id := by
    apply (pb a).hom_ext <;> rw [Category.assoc, forward_pr, ← Category.assoc, forward_pr,
      Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (pb b).hom_ext <;> rw [Category.assoc, forward_pr, ← Category.assoc, forward_pr,
      Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

end
end GLC1.ProjectiveLine.DualForms
