import GLCAmitsurAllChange
import GLCAmitsurLongTest

/-! A class of exact order two in normalized H₂. Use the Koszul source
for (2,X) shifted twice. The doubled representative is a nonzero map. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
open GLCAmitsurLong GLCAmitsurAll GLCAmitsurBoundedTest GLCAmitsurLongTest
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
namespace GLCAmitsurAllTest
attribute [local instance] HasDerivedCategory.standard bottom top

abbrev source := L⟦(-1:ℤ)⟧
abbrev arrow : source ⟶ tower T 2 := (shiftFunctor _ (-1:ℤ)).map v

theorem lower : source.IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact L.isZero_of_isStrictlyGE 0 (i + -1) (by omega)

theorem upper : source.IsStrictlyLE 4 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  exact L.isZero_of_isStrictlyLE 3 (i + -1) (by omega)

theorem free_terms (i : ℤ) : Projective (source.X i) := projective (i + -1)

attribute [local instance] lower upper

theorem gap : Gap T (2+1) := fun _ _ hi =>
  isZero_single_obj_X _ _ _ _ (ne_of_lt hi)

theorem live : Q.map arrow ≠ 0 := by
  intro h
  have e := (Q.commShiftIso (-1:ℤ)).hom.naturality v
  change Q.map arrow ≫ _ = _ ≫ (shiftFunctor _ (-1:ℤ)).map (Q.map v) at e
  rw [h,zero_comp] at e
  apply once_live
  apply (shiftFunctor _ (-1:ℤ)).map_injective
  rw [Functor.map_zero,← cancel_epi ((Q.commShiftIso (-1:ℤ)).app L).hom,comp_zero]
  exact e.symm

theorem double_nonzero : arrow + arrow ≠ 0 := by
  intro h
  apply twice_live
  apply (shiftFunctor _ (-1:ℤ)).map_injective
  rw [Functor.map_add,Functor.map_zero]
  exact h

def double_null : Homotopy (arrow + arrow) 0 := by
  have e := (double_track.shift (-1)).shift (-1)
  simp only [Functor.map_add,Functor.map_zero] at e
  exact e

def torsion : (normalized source T B).homology 2 :=
  represent ε unital gap.shorter arrow

theorem computes :
    GLCAmitsurAll.comparison ε unital gap 4 free_terms torsion =
      Q.map arrow ≫ (transport T 2).hom :=
  comparison_apply ε unital gap 4 free_terms arrow

theorem nonzero : torsion ≠ 0 := by
  intro h
  have e := computes
  rw [h,map_zero] at e
  apply live
  rw [← cancel_mono (transport T 2).hom,zero_comp]
  exact e.symm

theorem same_class :
    represent ε unital gap.shorter (arrow + arrow) =
      represent ε unital gap.shorter (0 : source ⟶ tower T 2) :=
  (represent_eq ε unital gap _ _).mpr ⟨double_null⟩

theorem order_two : torsion + torsion = 0 := by
  apply (GLCAmitsurAll.comparison ε unital gap 4 free_terms).injective
  have e := congrArg (GLCAmitsurAll.comparison ε unital gap 4 free_terms) same_class
  rw [comparison_apply,comparison_apply,Q.map_zero,zero_comp,Q.map_add] at e
  rw [map_zero,map_add,computes,← Preadditive.add_comp]
  exact e

end GLCAmitsurAllTest
