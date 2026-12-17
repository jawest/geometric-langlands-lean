import GLCIdemHomotopy
import GLCIdemComma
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

namespace Splitting
variable (s : Splitting p Y)

theorem projection_edge :
    IsIso (Cylinder.classOf (ambient k) (edge s.project)) := by
  apply (Square.apex_quasiIso k _).mpr
  rw [arrow_edge]
  exact inferInstanceAs (QuasiIso s.equivalence.hom)

theorem section_edge :
    IsIso (Cylinder.classOf (ambient k) (edge s.sectionMap)) := by
  apply (Square.apex_quasiIso k _).mpr
  rw [arrow_edge]
  exact inferInstanceAs (QuasiIso s.equivalence.inv)

variable (n : ℤ)

theorem left_h :
    homologyMap s.ι n ≫ homologyMap s.π n = 𝟙 _ := by
  rw [← homologyMap_comp,s.section_eq,homologyMap_id]

theorem right_h :
    homologyMap s.π n ≫ homologyMap s.ι n = homologyMap p n := by
  rw [← homologyMap_comp,s.proj]

theorem stable_h :
    homologyMap p n ≫ homologyMap s.π n = homologyMap s.π n := by
  rw [← homologyMap_comp,s.stable]

/-- The cohomology of the chosen splitting object is the image of H(p). -/
def imageIso : Y.homology n ≅ Limits.image (homologyMap p n) where
  hom := homologyMap s.ι n ≫ factorThruImage (homologyMap p n)
  inv := Limits.image.ι (homologyMap p n) ≫ homologyMap s.π n
  hom_inv_id := by
    rw [assoc,← assoc (factorThruImage _),Limits.image.fac,s.stable_h,s.left_h]
  inv_hom_id := by
    apply (cancel_mono (Limits.image.ι (homologyMap p n))).mp
    rw [assoc,assoc,assoc,Limits.image.fac,← assoc (homologyMap s.π n),s.right_h,id_comp]
    apply (cancel_epi (factorThruImage (homologyMap p n))).mp
    have e : homologyMap p n ≫ homologyMap p n = homologyMap p n := by
      rw [← homologyMap_comp,s.idem]
    simp only [← assoc,Limits.image.fac,e]

end Splitting

/-- The comparison is specified on all stages and in every degree. -/
def telescopeImage (p : X ⟶ X) (h : p ≫ p = p) (n : ℤ) :
    (tel p).homology n ≅ Limits.image (homologyMap p n) :=
  (canonical p h).cohomology n ≪≫ (canonical p h).imageIso n

theorem stage_image (p : X ⟶ X) (h : p ≫ p = p) (n : ℤ) (i : ℕ) :
    homologyMap (legMap (repeatMap p) i) n ≫ (telescopeImage p h n).hom =
    factorThruImage (homologyMap p n) := by
  let s := canonical p h
  change _ ≫ (s.cohomology n).hom ≫ homologyMap s.ι n ≫ factorThruImage _ = _
  rw [← assoc,s.stage_cohomology,← assoc,s.right_h]
  apply (cancel_mono (Limits.image.ι (homologyMap p n))).mp
  rw [assoc,Limits.image.fac,← homologyMap_comp,h]

end GLCFoundations.FieldStages.Weights.Telescope.Idem
