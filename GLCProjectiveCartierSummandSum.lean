import GLCProjectiveCartierSummandTotal
import GLCProjectiveCartierSummandTwist
import GLCProjectiveCartierSummandPush

/-! The ordinary direct image as a finite biproduct of the existing
equalizer twists. Index zero has weight 0 and the other p−1 have weight −1. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback
namespace GLC1.ProjectiveLine.Cartier.PowerSum
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart Direct PowerCover
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ) [NeZero p]
local notation "L₀" => LaurentPolynomial k

section
variable {C : Type*} [Category C] [Preadditive C] {X Y : C} {L N : Fin p → C}
    (u : X ≅ Y) (v : ∀ i, L i ≅ N i) (a : ∀ i, N i ⟶ Y) (b : ∀ i, Y ⟶ N i)
    (d : ∀ i, a i ≫ b i = 𝟙 _) (o : ∀ i r, i ≠ r → a i ≫ b r = 0)

include d o in
def assemble : Limits.Bicone L where
  pt := X
  ι i := (v i).hom ≫ a i ≫ u.inv
  π i := u.hom ≫ b i ≫ (v i).inv
  ι_π i r := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    by_cases h : i = r
    · subst r
      rw [← Category.assoc (a i), d, Category.id_comp, Iso.hom_inv_id]
      simp
    · rw [← Category.assoc (a i), o i r h, Limits.zero_comp, Limits.comp_zero, dif_neg h]

omit [NeZero p] in
theorem complete (h : ∑ i, b i ≫ a i = 𝟙 _) :
    ∑ i, (u.hom ≫ b i ≫ (v i).inv) ≫ ((v i).hom ≫ a i ≫ u.inv) = 𝟙 _ := by
  trans u.hom ≫ (∑ i, b i ≫ a i) ≫ u.inv
  · rw [Preadditive.sum_comp, Preadditive.comp_sum]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · rw [h, Category.id_comp, Iso.hom_inv_id]

end

def modes : Limits.Bicone (line k p) :=
  assemble p (pushIso k p) (lineIso k p)
    (fun i => (insert k p i).globalMap) (fun i => (project k p i).globalMap)
    (diagonal k p) (off_diagonal k p)

theorem modes_total :
    ∑ i, (modes k p).π i ≫ (modes k p).ι i = 𝟙 (directImage k p) :=
  complete p (pushIso k p) (lineIso k p)
    (fun i => (insert k p i).globalMap) (fun i => (project k p i).globalMap) (total k p)

def universal : (modes k p).IsBilimit :=
  isBilimitOfTotal (modes k p) (modes_total k p)

theorem exists_biproduct : HasBiproduct (line k p) :=
  hasBiproduct_of_total (modes k p) (modes_total k p)

attribute [local instance] exists_biproduct

def splitting : directImage k p ≅ ⨁ (line k p) :=
  biproduct.uniqueUpToIso _ (universal k p)

theorem splitting_projection (i : Fin p) :
    (splitting k p).hom ≫ biproduct.π (line k p) i = (modes k p).π i :=
  biproduct.lift_π (modes k p).π i

theorem splitting_inclusion (i : Fin p) :
    biproduct.ι (line k p) i ≫ (splitting k p).inv = (modes k p).ι i :=
  biproduct.ι_desc (modes k p).ι i

end
end GLC1.ProjectiveLine.Cartier.PowerSum
