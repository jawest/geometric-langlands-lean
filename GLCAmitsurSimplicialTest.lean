import GLCAmitsurSimplicialEquiv
import GLCAmitsurAllTest

/-! The twice-shifted Koszul resolution over ℤ[X]. Perturb the identity
by a nonzero homotopy differential. The resulting quasi-isomorphism
is not an isomorphism and acts trivially on the live H₂ class. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
open GLCAmitsurRoof GLCBoundedKoszul GLCAmitsurBoundedTest GLCAmitsurLongTest
open GLCAmitsurAllTest
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
namespace GLCAmitsurSimplicialTest
attribute [local instance] HasDerivedCategory.standard lower upper

def step (i j : ℤ) (_ : (ComplexShape.up ℤ).Rel j i) : K.X i ⟶ K.X j :=
  if h : i = 1 ∧ j = 0 then (K.XIsoOfEq h.1).hom ≫ minusSnd ≫ (K.XIsoOfEq h.2).inv else 0

def triple : K ⟶ K := 𝟙 _ + Homotopy.nullHomotopicMap' (C := K) (D := K) step

def witness : Homotopy triple (𝟙 K) := by
  apply Homotopy.equivSubZero.invFun
  rw [triple, add_sub_cancel_left]
  exact Homotopy.nullHomotopy' _

theorem three : triple.f 0 = 𝟙 line + (𝟙 line + 𝟙 line) := by
  rw [triple, HomologicalComplex.add_f_apply, HomologicalComplex.id_f,
    Homotopy.nullHomotopicMap'_f (show (ComplexShape.up ℤ).Rel (-1) 0 by decide) r01, d0]
  have h₀ : step 0 (-1) (by decide) = 0 := by simp [step]
  have h₁ : step 1 0 r01 = minusSnd := by
    simp only [step, and_self, dif_pos True.intro, XIsoOfEq_rfl, Iso.refl_inv, Iso.refl_hom,
      Category.comp_id, Category.id_comp]
    exact Category.comp_id minusSnd
  rw [h₀, h₁, zero_comp, add_zero, GLCAmitsurLongTest.factor]
  rfl

def r : source ⟶ source := (shiftFunctor _ (-1:ℤ)).map ((shiftFunctor _ (-1:ℤ)).map triple)

theorem not_iso : ¬ IsIso r := by
  intro h
  haveI : IsIso (r.f 2) :=
    (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) 2).map_isIso r
  haveI : IsIso (𝟙 line + (𝟙 line + 𝟙 line)) := by
    rw [← three]
    exact inferInstanceAs (IsIso (r.f 2))
  obtain ⟨x,hx⟩ := (ModuleCat.epi_iff_surjective (𝟙 line + (𝟙 line + 𝟙 line))).mp
    inferInstance (1:R)
  change (x:R) + (x+x) = 1 at hx
  have e := congrArg (Polynomial.eval (0:ℤ)) hx
  simp only [Polynomial.eval_add,Polynomial.eval_one] at e
  omega

theorem derived_id : Q.map r = 𝟙 _ := by
  have h := (witness.shift (-1)).shift (-1)
  simp only [Functor.map_id] at h
  exact (HomologicalComplexUpToQuasiIso.Q_map_eq_of_homotopy h).trans (Q.map_id _)

theorem quasi : QuasiIso r := by
  apply (isIso_Q_map_iff_quasiIso _ _).mp
  rw [derived_id]
  infer_instance

theorem connective : T.IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact isZero_single_obj_X _ _ _ _ (ne_of_lt hi)

attribute [local instance] quasi connective

theorem based : GLCDKFree.based (GLCAmitsurLong.pre r T B) :=
  GLCDKFree.simplicial ε unital 4 free_terms 4 free_terms r

theorem fixes : homologyMap (GLCAmitsurAll.chain r T B) 2 torsion = torsion := by
  apply (GLCAmitsurAll.comparison ε unital gap 4 free_terms).injective
  rw [GLCAmitsurAll.comparison_natural ε unital gap 4 free_terms 4 free_terms,
    derived_id,Category.id_comp]

end GLCAmitsurSimplicialTest
