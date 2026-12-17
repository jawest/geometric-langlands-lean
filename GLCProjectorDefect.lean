import GLCProjectorDisk
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open SimplicialCategory HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open PerfectNerve (Good)
variable {k : Type u} [Field k] {X Y : Ch k} {f : X ⟶ X}
namespace Example
open CochainComplex Preadditive
open SignedSpan.Rational (line)
open Idem.Rational (cube plane H V)

def readDisk (g : disk ⟶ disk) : ℚ :=
  let c := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
  (c.inv ≫ (mappingCone.inr (𝟙 line)).f 0 ≫ g.f 0 ≫
    (mappingCone.snd (𝟙 line)).v 0 0 (add_zero _) ≫ c.hom).hom (1 : ℚ)

theorem read_id : readDisk (𝟙 disk) = 1 := by
  unfold readDisk
  dsimp only
  rw [id_f,id_comp,← assoc ((mappingCone.inr (𝟙 line)).f 0),mappingCone.inr_f_snd_v,
    id_comp,Iso.inv_hom_id]
  rfl

theorem read_add (g h : disk ⟶ disk) : readDisk (g + h) = readDisk g + readDisk h := by
  simp [readDisk,add_comp,comp_add]

theorem disk_nonzero : ¬ IsZero disk := by
  intro h
  have e := read_id
  rw [h.eq_of_src (𝟙 disk) 0] at e
  simp [readDisk] at e

def measure (g : complex ⟶ complex) := readDisk (biprod.inr ≫ g ≫ biprod.snd)

theorem double : measure opMap = 2 := by
  rw [measure,← assoc,disk_in,add_comp,biprod.inr_snd,read_add,read_id]
  norm_num

theorem quadruple : measure (opMap ≫ opMap) = 4 := by
  rw [measure,← assoc,← assoc,disk_in,add_comp,disk_in,add_comp,read_add,
    add_comp,biprod.inr_snd,read_add,read_id]
  norm_num

theorem not_strict : opMap ≫ opMap ≠ opMap := by
  intro e
  have s := quadruple
  rw [e,double] at s
  norm_num at s

end Example
end GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
