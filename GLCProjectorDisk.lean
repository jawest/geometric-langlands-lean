import GLCProjectorParallel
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

abbrev disk := mappingCone (𝟙 line)
abbrev complex := cube ⊞ disk

abbrev π : complex ⟶ plane := biprod.fst ≫ Idem.Rational.split.π
abbrev ι : plane ⟶ complex := Idem.Rational.split.ι ≫ biprod.inl
abbrev keep := π ≫ ι
abbrev noise : complex ⟶ complex := (biprod.snd : complex ⟶ disk) ≫ biprod.inr

/-- Projection onto the first two coordinates on the cube, doubling
on the contractible disk. -/
abbrev opMap := keep + (noise + noise)

theorem retract : ι ≫ π = 𝟙 _ := by
  rw [ι,π,assoc,biprod.inl_fst_assoc,Idem.Rational.split.section_eq]

theorem keep_square : keep ≫ keep = keep := by
  unfold keep
  rw [assoc,← assoc ι,retract,id_comp]

def diskContraction : Homotopy (𝟙 disk) 0 := mappingCone.homotopyToZeroOfId line

def nullNoise : Homotopy noise 0 := by
  simpa only [comp_id,comp_zero,zero_comp] using
    ((diskContraction.compLeft (biprod.snd : complex ⟶ disk)).compRight
      (biprod.inr : disk ⟶ complex))

def erase : Homotopy opMap keep := by
  simpa only [add_zero] using (Homotopy.refl keep).add (nullNoise.add nullNoise)

def squareHomotopy : Homotopy (opMap ≫ opMap) opMap :=
  (erase.comp erase).trans ((Homotopy.ofEq keep_square).trans erase.symm)

theorem disk_in :
    (biprod.inr : disk ⟶ complex) ≫ opMap = biprod.inr + biprod.inr := by
  simp only [opMap,comp_add,keep,π,noise,← assoc,biprod.inr_fst,biprod.inr_snd,
    zero_comp,id_comp,zero_add]

theorem cube_out :
    (biprod.inl : cube ⟶ complex) ≫ opMap ≫ biprod.fst = Idem.Rational.projection := by
  simp only [opMap,add_comp,comp_add,keep,π,ι,noise,assoc,biprod.inl_fst,
    biprod.inr_fst,comp_zero,comp_id,add_zero,biprod.inl_fst_assoc,Idem.Rational.split.proj]

end Example
end GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
