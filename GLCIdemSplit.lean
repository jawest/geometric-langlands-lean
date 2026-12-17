import GLCIdemSum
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

structure Splitting (p : X ⟶ X) (Y : Ch k) where
  π : X ⟶ Y
  ι : Y ⟶ X
  proj : π ≫ ι = p
  section_eq : ι ≫ π = 𝟙 _

/-- The categorical image in complexes supplies a strict splitting. -/
def canonical (p : X ⟶ X) (h : p ≫ p = p) : Splitting p (Limits.image p) where
  π := factorThruImage p
  ι := Limits.image.ι p
  proj := Limits.image.fac _
  section_eq := by
    apply (cancel_epi (factorThruImage p)).mp
    apply (cancel_mono (Limits.image.ι p)).mp
    rw [← assoc,Limits.image.fac,comp_id,assoc,Limits.image.fac,h]

namespace Splitting
variable (s : Splitting p Y)

include s in
theorem idem : p ≫ p = p := by
  rw [← s.proj,assoc,← assoc s.ι,s.section_eq,id_comp]

theorem stable : p ≫ s.π = s.π := by
  rw [show p ≫ s.π = (s.π ≫ s.ι) ≫ s.π from congrArg (· ≫ s.π) s.proj.symm,
    assoc,s.section_eq,comp_id]

abbrev sectionMap : Y ⟶ tel p := s.ι ≫ headMap p

def project : tel p ⟶ Y :=
  mappingCone.desc (delta p) 0 (fold s.π) (by
    rw [δ_zero,delta_fold _ _ s.stable,Cochain.ofHom_zero])

theorem restrict_project : mappingCone.inr (delta p) ≫ s.project = fold s.π :=
  mappingCone.inr_desc _ _ _ _

theorem leg_project (i : ℕ) : legMap (repeatMap p) i ≫ s.project = s.π := by
  change (atIndex X i ≫ mappingCone.inr (delta p)) ≫ s.project = _
  rw [assoc,s.restrict_project,row_fold]

theorem inverse : s.sectionMap ≫ s.project = 𝟙 _ := by
  rw [sectionMap,headMap,assoc,s.leg_project,s.section_eq]

theorem decompose : back p ≫ delta p + fold s.π ≫ s.ι ≫ atIndex X 0 = 𝟙 (total X) := by
  apply component_ext
  intro i
  rw [comp_add,right_row _ s.idem,← assoc (atIndex X i) (fold s.π),row_fold,← assoc s.π,
    s.proj,sub_add_cancel,comp_id]

end Splitting

end GLCFoundations.FieldStages.Weights.Telescope.Idem
