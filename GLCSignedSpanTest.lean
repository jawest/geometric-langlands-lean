import GLCSignedSpanSquare

/-! # Two nonzero legs on the rational line and the actual normalized tracks -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex Preadditive
set_option warningAsError true
noncomputable section
namespace GLCFoundations.SignedSpan.Rational
open CoherentNerve
local instance : SimplicialCategory (CochainComplex (ModuleCat ℚ) ℤ) :=
  mappingSimplicialCategory ℚ

abbrev line := singleAt (ModuleCat.of ℚ ℚ) 0
abbrev a := 𝟙 line
abbrev b := 𝟙 line + 𝟙 line
abbrev d := signed a b

def value (x : line ⟶ line) : ℚ :=
  let e := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
  (e.inv ≫ x.f 0 ≫ e.hom).hom (1 : ℚ)

theorem value_a : value a = 1 := by
  simp [value,a]

theorem value_b : value b = 2 := by
  simp [value,b]
  norm_num

theorem signs : value (d ≫ biprod.fst) = 1 ∧ value (d ≫ biprod.snd) = -2 := by
  have h : value (-b) = - value b := by simp [value]
  unfold d signed
  rw [sub_comp,sub_comp,Category.assoc,Category.assoc,Category.assoc,Category.assoc,
    biprod.inl_fst,biprod.inr_fst,biprod.inl_snd,biprod.inr_snd,Category.comp_id,Category.comp_id,
    comp_zero,comp_zero,sub_zero,zero_sub,h,value_a,value_b]
  exact ⟨rfl,rfl⟩

def coeff (s : (mappingModule ℚ line (mappingCone d)) _⦋1⦌) : ℚ :=
  let e := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
  let y := ((simplexRead ℚ line (mappingCone d) 1).hom s).v 0 (-1) (by decide)
  let p := (mappingCone.fst d).1.v (-1) 0 (by decide)
  (e.inv ≫ y ≫ p ≫ e.hom).hom (1 : ℚ)

def lowerPath : (mappingModule ℚ line (mappingCone d)) _⦋1⦌ :=
  trianglePath (C := CochainComplex (ModuleCat ℚ) ℤ) (triL ℚ a b)
def upperPath : (mappingModule ℚ line (mappingCone d)) _⦋1⦌ :=
  trianglePath (C := CochainComplex (ModuleCat ℚ) ℤ) (triR ℚ a b)

theorem paths : coeff lowerPath = 1 ∧ coeff upperPath = 0 := by
  have hl : lowerPath = film ℚ a b := triL_path ℚ a b
  have hr : upperPath = ((mappingModule ℚ line (mappingCone d)).σ 0).hom
      ((vertexHomEquiv ℚ _ _).symm (seamMap a b)) := by
    rw [← mappingSimplicialCategory_vertex ℚ]
    exact (triR_path ℚ a b).trans (ConeRotation.constant_degen (seamMap a b)).symm
  unfold coeff
  dsimp only
  unfold d
  rw [hl,hr,film_read,mappingCone.inl_v_fst_v_assoc,Iso.inv_hom_id,simplexRead_degenerate,
    HomComplex.Cochain.zero_v,zero_comp,comp_zero]
  exact ⟨rfl,rfl⟩

end GLCFoundations.SignedSpan.Rational
