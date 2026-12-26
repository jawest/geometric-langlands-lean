import GLCTrackExample
import GLCHigherSigned

/-! A degree-two probe and a track with nonzero signed differential.
Dropping the track does not define a triangle with the same edges. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.CoherentThree
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve CochainComplex CochainComplex.HomComplex ConeTrack ConeRotation
variable {k : Type u} [Field k] {A B T U P : Ch k} {f : A ⟶ B} {g : B ⟶ T} {l : A ⟶ T}

namespace Signed
open HigherRight.Sample (L)
open Example HomologicalComplex Preadditive

abbrev negId : L ⟶ L := -𝟙 L
def basis : L.X (-2) ≅ ModuleCat.of ℚ ℚ :=
  singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)

def score (d : Cochain L (top negId) 0) : ℚ :=
  (basis.inv ≫ d.v (-2) (-2) rfl ≫
    (biprod.snd : top negId ⟶ mappingCone negId).f (-2) ≫
    (mappingCone.snd negId).v (-2) (-2) rfl ≫ basis.hom).hom (1 : ℚ)

abbrev Data := Track negId (short negId) (long negId)
abbrev actual : Data := bridge negId

theorem forced (t : Data) : score (δ (-1) 0 t.read) = -1 := by
  have h : (negId ≫ short negId) ≫ biprod.snd = -mappingCone.inr negId := by
    rw [assoc,short,add_comp,biprod.inl_snd,assoc,biprod.inr_snd,comp_id,zero_add]
    exact (neg_comp _ _).trans (congrArg Neg.neg (id_comp _))
  have b : long negId ≫ biprod.snd = 0 := by simp [long]
  rw [t.differential]
  unfold score
  simp only [Cochain.sub_v,Cochain.ofHom_v,sub_comp,comp_sub]
  simp only [← assoc,← HomologicalComplex.comp_f,h,b]
  simp [mappingCone.inr_f_snd_v_assoc]

theorem reverse : score (δ (-1) 0 (-actual.read)) = 1 := by
  have v (x : Cochain L (top negId) 0) : score (-x) = -score x := by simp [score]
  rw [δ_neg,v,forced,neg_neg]

theorem no_zero (t : Data) : t.read ≠ 0 := by
  intro h
  have a := forced t
  rw [h,δ_zero] at a
  simp [score] at a

theorem no_reverse (t : Data) : t.read ≠ -actual.read := by
  intro h
  have a := forced t
  rw [h,reverse] at a
  norm_num at a

theorem different : negId ≫ short negId ≠ long negId := by
  intro e
  have a := forced actual
  rw [actual.differential,e,sub_self] at a
  simp [score] at a

local instance : SimplicialCategory (Ch ℚ) := mappingSimplicialCategory ℚ

theorem not_strict : actual.simplex ≠ triangle negId (short negId) := by
  intro h
  have v := actual.faces.2.2
  rw [h] at v
  exact different (edge_injective ((triangle_faces negId (short negId)).2.2.symm.trans v))

end Signed
end GLCFoundations.FilteredField.CoherentThree
