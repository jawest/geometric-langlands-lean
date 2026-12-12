import GLCDgHZero
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# A strict mapping cone test

The right inclusion into Mathlib's cone splits on graded objects. Its
retraction is a cochain and need not be closed. The differential of the
degree −1 left inclusion is the given map followed by the right inclusion.
These two identities alone obstruct strict cones in the split field model.
The test makes no assertion about cones up to homotopy.
-/

open CategoryTheory CochainComplex CochainComplex.HomComplex

set_option warningAsError true

universe r v u

namespace GLCFoundations

namespace DgModel

variable {R : Type r} [CommRing R] {X : Type u} (D : DgModel.{r, v, u} R X)
variable {x y z : X}

/-- The part of the cone data needed to recover the input from the
differential of the left inclusion. No universal property is assumed. -/
structure ConeInclusions (f : D.CyclesZero x y) (z : X) where
  inl : (D.hom x z).X (-1)
  inr : D.CyclesZero y z
  snd : (D.hom z y).X 0
  d_inl : ((D.hom x z).d (-1) 0).hom inl = D.comp (zero_add 0) f.val inr.val
  inr_snd : D.comp (zero_add 0) inr.val snd = D.id y

variable {D}

/-- First take the differential, then project. The order matters since
the graded projection need not commute with the differential. -/
theorem ConeInclusions.recover {f : D.CyclesZero x y} (c : D.ConeInclusions f z) :
    D.comp (zero_add 0) (((D.hom x z).d (-1) 0).hom c.inl) c.snd = f.val := by
  rw [c.d_inl, D.assoc f.val c.inr.val c.snd (zero_add 0) (zero_add 0) (by decide),
    c.inr_snd]
  exact D.comp_id f.val

/-- Only the differential from degree −1 to degree zero has to vanish. -/
theorem ConeInclusions.eq_zero {f : D.CyclesZero x y} (c : D.ConeInclusions f z)
    (h : (D.hom x z).d (-1) 0 = 0) : f.val = 0 := by
  rw [← c.recover, h]
  change D.comp (zero_add 0) (0 : (D.hom x z).X 0) c.snd = 0
  rw [map_zero, LinearMap.zero_apply]

end DgModel

section Ambient

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable (R : Type r) [CommRing R] [Linear R A]
variable {F G : CochainComplex A ℤ} (φ : F ⟶ G) [HomologicalComplex.HasHomotopyCofiber φ]

/-- The actual mapping cone realizes the test for every chain map
whose homotopy cofiber exists. The sign is Mathlib's `δ (-1) 0` sign. -/
noncomputable def mappingConeInclusions :
    (cochainDgModel (A := A) R).ConeInclusions (cochainCycleOfHom R φ) (mappingCone φ) where
  inl := mappingCone.inl φ
  inr := cochainCycleOfHom R (mappingCone.inr φ)
  snd := mappingCone.snd φ
  d_inl := (mappingCone.δ_inl φ).trans (Cochain.ofHom_comp φ (mappingCone.inr φ))
  inr_snd := mappingCone.inr_snd φ

end Ambient

section Split

variable (k : Type u) [Field k]
local notation "S" => splitFieldDgModel k

/-- In the full split model only a zero arrow can have these data. -/
theorem splitField_noConeInclusions {V W : ℤ → ModuleCat.{u} k}
    (f : (S).CyclesZero V W) (hf : f.val ≠ 0) (Z : ℤ → ModuleCat.{u} k) :
    ¬ Nonempty ((S).ConeInclusions f Z) := by
  rintro ⟨c⟩
  exact hf (c.eq_zero (splitFieldDgHom_d_eq_zero k V Z (-1) 0))

/-- The identity on a copy of the field in every degree is nonzero. -/
theorem splitField_ground_id_ne_zero :
    (S).id (fun _ => ModuleCat.of k k) ≠ 0 := by
  let K := zeroDifferentialComplex (fun _ => ModuleCat.of k k)
  intro h
  change Cochain.ofHom (𝟙 K) = 0 at h
  have e := congrArg (fun z : Cochain K K 0 => z.v 0 0 (add_zero 0)) h
  simp only [Cochain.ofHom_v, HomologicalComplex.id_f, Cochain.zero_v] at e
  exact one_ne_zero (α := k) (congrArg (fun f => f.hom (1 : k)) e)

/-- The same identity admits the data in all complexes, while no split
complex can carry them within the split model. -/
theorem splitField_identity_cone_test :
    let V : ℤ → ModuleCat.{u} k := fun _ => ModuleCat.of k k
    let K := zeroDifferentialComplex V
    Nonempty ((cochainDgModel (A := ModuleCat.{u} k) k).ConeInclusions
      (cochainCycleOfHom k (𝟙 K)) (mappingCone (𝟙 K))) ∧
    ∀ Z : ℤ → ModuleCat.{u} k, ¬ Nonempty ((S).ConeInclusions ((S).cycleId V) Z) := by
  intro V K
  exact ⟨⟨mappingConeInclusions k (𝟙 K)⟩,
    splitField_noConeInclusions k ((S).cycleId V) (splitField_ground_id_ne_zero k)⟩

end Split

end GLCFoundations
