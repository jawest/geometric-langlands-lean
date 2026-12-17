import GLCIdemSplit
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
variable {k : Type u} [Field k] {X Y : Ch k}
open Preadditive CochainComplex HomComplex HomologicalComplex
variable {p : X ⟶ X}

/-- Degree −1 homotopy on the unshifted summand of the cone of id − shift. -/
def correction (p : X ⟶ X) : Cochain (total X) (tel p) (-1) :=
  (Cochain.ofHom (back p)).comp (mappingCone.inl (delta p)) (zero_add _)

theorem correction_left (p : X ⟶ X) (h : p ≫ p = p) :
    (Cochain.ofHom (delta p)).comp (correction p) (zero_add _) = mappingCone.inl (delta p) := by
  rw [correction,← Cochain.comp_assoc_of_first_is_zero_cochain,← Cochain.ofHom_comp,
    left_inverse p h,Cochain.id_comp]

theorem correction_d (p : X ⟶ X) :
    δ (-1) 0 (correction p) = Cochain.ofHom ((back p ≫ delta p) ≫ mappingCone.inr (delta p)) := by
  rw [correction,δ_ofHom_comp,mappingCone.δ_inl,← Cochain.ofHom_comp,assoc]

namespace Splitting
variable (s : Splitting p Y)

theorem shifted_zero :
    (mappingCone.inl (delta p)).comp (Cochain.ofHom s.project) (add_zero _) = 0 :=
  mappingCone.inl_desc _ _ _ _

theorem projection_d :
    δ (-1) 0 (correction p) +
    Cochain.ofHom (mappingCone.inr (delta p) ≫ s.project ≫ s.sectionMap) =
    Cochain.ofHom (mappingCone.inr (delta p)) := by
  rw [correction_d,← assoc (mappingCone.inr _),s.restrict_project,← Cochain.ofHom_add]
  apply congrArg Cochain.ofHom
  have e := congrArg (fun r => r ≫ mappingCone.inr (delta p)) s.decompose
  dsimp only at e
  rw [add_comp,assoc (fold _),assoc s.ι,id_comp] at e
  exact e

/-- The unshifted component is corrected by the finite prefix operator.
On the shifted component its composite with id − shift is the identity. -/
def homotopy : Homotopy (𝟙 (tel p)) (s.project ≫ s.sectionMap) :=
  mappingCone.descHomotopy (delta p) _ _ 0 (correction p) (by
    rw [δ_zero,zero_add,Cochain.comp_id,correction_left p s.idem,Cochain.ofHom_comp,
      ← Cochain.comp_assoc_of_second_is_zero_cochain,s.shifted_zero,Cochain.zero_comp,add_zero])
    (by rw [comp_id,s.projection_d])

def equivalence : HomotopyEquiv (tel p) Y where
  hom := s.project
  inv := s.sectionMap
  homotopyHomInvId := s.homotopy.symm
  homotopyInvHomId := by rw [s.inverse]

abbrev cohomology (n : ℤ) : (tel p).homology n ≅ Y.homology n :=
  s.equivalence.toHomologyIso n

theorem stage_cohomology (n : ℤ) (i : ℕ) :
    homologyMap (legMap (repeatMap p) i) n ≫ (s.cohomology n).hom = homologyMap s.π n := by
  change homologyMap _ n ≫ homologyMap s.project n = _
  rw [← homologyMap_comp,s.leg_project]

theorem head_cohomology (n : ℤ) :
    homologyMap (headMap p) n = homologyMap s.π n ≫ (s.cohomology n).inv :=
  (Iso.eq_comp_inv _).mpr (s.stage_cohomology n 0)

end Splitting

def imageEquiv (p : X ⟶ X) (h : p ≫ p = p) : HomotopyEquiv (tel p) (Limits.image p) :=
  (canonical p h).equivalence

end GLCFoundations.FieldStages.Weights.Telescope.Idem
