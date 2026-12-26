import GLCAmitsurProdLaw
import GLCAmitsurProdKernel
import GLCMappingSingle

/-! Rational test of the transferred chain map and the unit obstruction.
The disk has its first nonzero term in degree one, so all three inputs
are connective. Only the earlier cochain contributes a differential. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open GLCAmitsurRoof GLCAmitsurLong GLCFoundations
open GLCFoundations.AlexanderWhitney
open GLCAmitsurDG hiding project
open scoped TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 230000
namespace GLCAmitsurProdTest

open GLCAmitsurProd CochainComplex.HomComplex ComplexShape HomologicalComplex

abbrev V := ModuleCat.of ℚ ℚ
theorem adjacent : (up ℤ).Rel 1 2 := by decide
abbrev E : ZCh ℚ := double (𝟙 V) adjacent
abbrev F := singleAt V 1
abbrev G := singleAt V 0
abbrev e₀ := doubleXIso₀ (𝟙 V) adjacent
abbrev e₁ := doubleXIso₁ (𝟙 V) adjacent (by decide)
abbrev s := singleObjXSelf (up ℤ) 1 V
abbrev t := singleObjXSelf (up ℤ) 0 V

theorem disk : E.IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact isZero_double_X (𝟙 V) adjacent i (by omega) (by omega)

theorem middle : F.IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact isZero_single_obj_X _ _ _ _ (by omega)

theorem last : G.IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact isZero_single_obj_X _ _ _ _ (by omega)

attribute [local instance] disk middle last

def f : Cochain E F (-1) := Cochain.mk fun i j _ =>
  if hi : i = 2 then
    if hj : j = 1 then eqToHom (congrArg E.X hi) ≫ e₁.hom ≫ s.inv ≫
      eqToHom (congrArg F.X hj.symm)
    else 0
  else 0

def g : Cochain F G (-1) := Cochain.mk fun i j _ =>
  if hi : i = 1 then
    if hj : j = 0 then eqToHom (congrArg F.X hi) ≫ s.hom ≫ t.inv ≫
      eqToHom (congrArg G.X hj.symm)
    else 0
  else 0

theorem hg : g.v 1 0 (by decide) = s.hom ≫ t.inv := by
  simp only [g,Cochain.mk_v,dite_true,eqToHom_refl,Category.id_comp,Category.comp_id]

theorem hf : f.v 2 1 (by decide) = e₁.hom ≫ s.inv := by
  simp only [f,Cochain.mk_v,dite_true,eqToHom_refl,Category.id_comp,Category.comp_id]

abbrev ε : ℚ →ₗ[ℚ] ℚ := LinearMap.id

def signedValue : Cochain E G (-1) :=
  let K := mappingChainObj ℚ F G
  let L := mappingChainObj ℚ E F
  let c := totalTensorMap (mappingChainIso ℚ F G).inv (mappingChainIso ℚ E F).inv ≫
    totalTensorMap (put F G ℚ) (put E F ℚ) ≫ product E F G ε ≫ output E G ε
  (summand K L (show 1+1 = 2 from rfl) ≫ (totalTensor K L).d 2 1 ≫
    c.f 1 ≫ TruncatedHom.read (linearHomComplex ℚ E G) 1).hom
      (mappingOne ℚ F G g ⊗ₜ[ℚ] mappingOne ℚ E F f)

theorem minus_one : (e₀.inv ≫ signedValue.v 1 0 (by decide) ≫ t.hom).hom (1 : ℚ) = -1 := by
  unfold signedValue
  dsimp only
  rw [product_strict E F G ε rfl]
  erw [mappingChainsComp_boundary ℚ E F G g f]
  rw [δ_v _ _ (by decide) _ 1 0 _ (-1) 2 (by decide) (by decide),
    Cochain.comp_v f g _ 2 1 0 (by decide) (by decide)]
  have hd : E.d 1 2 = e₀.hom ≫ 𝟙 V ≫ e₁.inv :=
    double_d (𝟙 V) adjacent (by decide)
  have hz : G.d (-1) 0 = 0 := single_obj_d _ _ _ _ _
  rw [hg,hf,hd,hz,Limits.comp_zero,zero_add,Int.negOnePow_neg,Int.negOnePow_one,
    Units.neg_smul,one_smul]
  simp only [Preadditive.neg_comp,Preadditive.comp_neg,Category.assoc,
    Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.id_comp,Category.comp_id]
  rfl

theorem not_plus : (e₀.inv ≫ signedValue.v 1 0 (by decide) ≫ t.hom).hom (1 : ℚ) ≠ 1 := by
  rw [minus_one]
  norm_num

theorem visible : matrix g ≠ 0 := by
  intro z
  have h : g.v 1 0 (by decide) = 0 := (entry g 1 0 (by decide)).symm.trans
    (congrArg (fun x : Mat F G (-1) => x.val 1 0) z)
  rw [hg] at h
  have e := congrArg (fun a => (s.inv ≫ a ≫ t.hom).hom (1 : ℚ)) h
  simp only [Category.assoc,Iso.inv_hom_id,Iso.inv_hom_id_assoc,Category.comp_id,
    Limits.zero_comp,Limits.comp_zero] at e
  exact one_ne_zero e

theorem strict_units_fail :
    leftAction F G ε ≠ 𝟙 _ ∧ rightAction F G ε ≠ 𝟙 _ := by
  rw [left F G ε rfl,right F G ε rfl]
  exact ⟨moves ε rfl (matrix g) visible,moves ε rfl (matrix g) visible⟩

/-- Even replacing the proposed unit cannot give a strict unit on
this pair. No preparation map into either input tensor is a section. -/
theorem no_section (M : ZCh ℚ) [M.IsStrictlyGE 0]
    (a : simplicialWord F G ℚ ⟶ pointwise (simplicialWord M G ℚ) (simplicialWord F M ℚ)) :
    a ≫ GLCAmitsurProd.compose F M G ε ≠ 𝟙 _ := by
  intro h
  have z := congrArg (fun b => b ≫ GLCAmitsurDG.project F G ε ≫ embed F G ℚ) h
  dsimp only at z
  rw [Category.id_comp,Category.assoc,← Category.assoc (GLCAmitsurProd.compose _ _ _ _),
    compose_project _ _ _ ε rfl,Category.assoc _ (dgComp _ _ _) (embed _ _ _)] at z
  exact moves ε rfl (matrix g) visible (z.symm.trans h)

end GLCAmitsurProdTest
