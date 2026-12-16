import GLCSignedCospanSquare

/-! # Two nonzero legs on the rational line and the actual normalized tracks -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex Preadditive
set_option warningAsError true
noncomputable section
namespace GLCFoundations.SignedCospan.Rational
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

theorem signs : value (biprod.inl ≫ d) = 1 ∧ value (biprod.inr ≫ d) = -2 := by
  have h : value (-b) = - value b := by simp [value]
  unfold d signed
  rw [comp_sub,comp_sub,← Category.assoc,← Category.assoc,← Category.assoc,← Category.assoc,
    biprod.inl_fst,biprod.inr_fst,biprod.inl_snd,biprod.inr_snd,Category.id_comp,Category.id_comp,
    zero_comp,zero_comp,sub_zero,zero_sub,h,value_a,value_b]
  exact ⟨rfl,rfl⟩

def coeff (s : (mappingModule ℚ (FiberCone.obj d) line) _⦋1⦌) : ℚ :=
  let e := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
  let y := ((simplexRead ℚ (FiberCone.obj d) line 1).hom s).v 1 0 (by decide)
  let p := (mappingCone.inr d).f 0
  (e.inv ≫ p ≫ y ≫ e.hom).hom (1 : ℚ)

def lowerPath : (mappingModule ℚ (FiberCone.obj d) line) _⦋1⦌ :=
  trianglePath (C := CochainComplex (ModuleCat ℚ) ℤ) (triL ℚ a b)
def upperPath : (mappingModule ℚ (FiberCone.obj d) line) _⦋1⦌ :=
  trianglePath (C := CochainComplex (ModuleCat ℚ) ℤ) (triR ℚ a b)

theorem paths : coeff lowerPath = -1 ∧ coeff upperPath = 0 := by
  have hl : lowerPath = film ℚ a b := triL_path ℚ a b
  have hr : upperPath = ((mappingModule ℚ (FiberCone.obj d) line).σ 0).hom
      ((vertexHomEquiv ℚ _ _).symm (seamMap a b)) := by
    rw [← mappingSimplicialCategory_vertex ℚ]
    exact (triR_path ℚ a b).trans (ConeRotation.constant_degen (seamMap a b)).symm
  have h : (mappingCone.inr d).f 0 ≫
      ((simplexRead ℚ (FiberCone.obj d) line 1).hom lowerPath).v 1 0 (by decide) =
      -(𝟙 (line.X 0)) := by
    unfold d
    rw [hl,film_read,FiberCone.trace,HomComplex.Cochain.mk_v,comp_neg]
    exact congrArg Neg.neg (mappingCone.inr_f_snd_v _ 0)
  unfold coeff
  dsimp only
  rw [← Category.assoc ((mappingCone.inr d).f 0),h,neg_comp,comp_neg,Category.id_comp,
    Iso.inv_hom_id,hr,simplexRead_degenerate,HomComplex.Cochain.zero_v,zero_comp,comp_zero,comp_zero]
  exact ⟨rfl,rfl⟩

end GLCFoundations.SignedCospan.Rational
