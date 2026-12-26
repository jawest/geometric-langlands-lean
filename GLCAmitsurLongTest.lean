import GLCAmitsurLongChange
import GLCAmitsurBoundedTest
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
open GLCAmitsurLong GLCAmitsurLoop GLCAmitsurRoof GLCAmitsurBarTwo
open GLCAmitsurWord hiding K
open GLCBoundedKoszul GLCAmitsurBoundedTest
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
namespace GLCAmitsurLongTest
attribute [local instance] HasDerivedCategory.standard below above

abbrev L := K⟦(-1:ℤ)⟧
abbrev v : L ⟶ T⟦(-1:ℤ)⟧ := (shiftFunctor _ (-1:ℤ)).map numerator

theorem bottom : L.IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact K.isZero_of_isStrictlyGE 0 (i + -1) (by omega)

theorem top : L.IsStrictlyLE 3 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  exact K.isZero_of_isStrictlyLE 2 (i + -1) (by omega)

theorem projective (i : ℤ) : Projective (L.X i) := proj (i + -1)

attribute [local instance] bottom top

theorem h₂ : IsZero (T.X (-2)) := isZero_single_obj_X _ _ _ _ (by decide)

def minusSnd : plane ⟶ line := ModuleCat.ofHom (-(LinearMap.snd R R R))

theorem factor : column ≫ minusSnd = 𝟙 line + 𝟙 line := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change -((-2:R)*x) = x + x
  ring

def primitive (i j : ℤ) : K.X i ⟶ T.X j :=
  if h : i = 1 ∧ j = 0 then
    (K.XIsoOfEq h.1).hom ≫ minusSnd ≫
      (singleObjXSelf (ComplexShape.up ℤ) 0 line).inv ≫ (T.XIsoOfEq h.2).inv
  else 0

def double_track : Homotopy (numerator + numerator) 0 where
  hom := primitive
  zero := by
    intro i j h
    apply dif_neg
    rintro ⟨rfl,rfl⟩
    exact h rfl
  comm := by
    intro i
    by_cases h : i = 0
    · subst i
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by decide),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by decide),
        target_below.eq_of_tgt (primitive 0 (-1)) 0,zero_comp,add_zero,zero_f_apply,add_zero,
        HomologicalComplex.add_f_apply,d0]
      unfold numerator
      rw [mkHomToSingle_f]
      simp only [primitive, and_self, dif_pos True.intro, dif_pos (show (1:ℤ) = 1 ∧ (0:ℤ) = 0 from ⟨rfl,rfl⟩),
        XIsoOfEq_rfl, Iso.refl_inv,Iso.refl_hom,Category.comp_id,Category.id_comp]
      rw [← Category.assoc, factor,Preadditive.add_comp]
    · exact (isZero_single_obj_X _ _ _ _ h).eq_of_tgt _ _

theorem twice_live : v + v ≠ 0 := by
  intro h
  have z : numerator + numerator = 0 := by
    apply (shiftFunctor _ (-1:ℤ)).map_injective
    rw [Functor.map_add,Functor.map_zero]
    exact h
  have e := congrArg (fun f => f.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 line).hom) z
  dsimp only at e
  rw [HomologicalComplex.add_f_apply,zero_f_apply] at e
  unfold numerator at e
  rw [mkHomToSingle_f,Preadditive.add_comp,zero_comp] at e
  change ((𝟙 line ≫ _) ≫ _ : line ⟶ line) + ((𝟙 line ≫ _) ≫ _) = 0 at e
  rw [Category.id_comp,Iso.inv_hom_id] at e
  have a := congrArg (fun f => f (1:R)) e
  change (1:R)+1 = 0 at a
  have t := congrArg (Polynomial.eval (0:ℤ)) a
  norm_num at t

theorem twice_zero : Q.map (v+v) = 0 := by
  have h := double_track.shift (-1)
  rw [Functor.map_add,Functor.map_zero] at h
  exact (HomologicalComplexUpToQuasiIso.Q_map_eq_of_homotopy h).trans (Q.map_zero _ _)

theorem once_live : Q.map v ≠ 0 := by
  intro h
  have e := (Q.commShiftIso (-1:ℤ)).hom.naturality numerator
  change Q.map v ≫ _ = _ ≫ (shiftFunctor _ (-1:ℤ)).map (Q.map numerator) at e
  rw [h,zero_comp] at e
  apply GLCAmitsurBoundedTest.detected
  apply (shiftFunctor _ (-1:ℤ)).map_injective
  rw [Functor.map_zero,← cancel_epi ((Q.commShiftIso (-1:ℤ)).app K).hom,comp_zero]
  exact e.symm

def path (f : L ⟶ T⟦(-1:ℤ)⟧) : piOne (simplicialWord L T B) :=
  (piHomology _).symm (Multiplicative.ofAdd (realize ε unital target_below f))

theorem read_path (f : L ⟶ T⟦(-1:ℤ)⟧) :
    (loops ε unital target_below h₂ 3 projective (path f)).toAdd =
      Q.map f ≫ ((Q.commShiftIso (-1:ℤ)).app T).hom := by
  change first ε unital target_below h₂ 3 projective
    (piHomology _ ((piHomology _).symm _)).toAdd = _
  rw [MulEquiv.apply_symm_apply]
  exact first_realize ε unital target_below h₂ 3 projective f

theorem nonidentity : path v ≠ 1 := by
  intro h
  have e := read_path v
  rw [h,map_one] at e
  apply once_live
  rw [← cancel_mono ((Q.commShiftIso (-1:ℤ)).app T).hom,zero_comp]
  exact e.symm

theorem square : path v * path v = 1 := by
  apply (loops ε unital target_below h₂ 3 projective).injective
  rw [map_mul,map_one]
  apply Multiplicative.toAdd.injective
  change (loops ε unital target_below h₂ 3 projective (path v)).toAdd +
    (loops ε unital target_below h₂ 3 projective (path v)).toAdd = 0
  rw [read_path,← Preadditive.add_comp,← Q.map_add,twice_zero,
    zero_comp]

theorem boundary_eq :
    realize ε unital target_below (v+v) = realize ε unital target_below (0 : L ⟶ T⟦(-1:ℤ)⟧) := by
  apply (first ε unital target_below h₂ 3 projective).injective
  rw [first_realize,first_realize,twice_zero,Q.map_zero]

def odd (f : L ⟶ T⟦(-1:ℤ)⟧) : strictPart (portion L) (portion T) (-1) :=
  lower (portion L) T 0 (diagonalCycle (restrict f)).val

theorem odd_injective : Function.Injective odd := by
  intro f g h
  have inj : Function.Injective (lower (portion L) T 0) :=
    (ModuleCat.mono_iff_injective (lowerIso (portion L) T target_below 0).hom).mp inferInstance
  have e := inj (show lower (portion L) T 0 (diagonalCycle (restrict f)).val =
      lower (portion L) T 0 (diagonalCycle (restrict g)).val from h)
  apply HomologicalComplex.hom_ext
  intro i
  cases i with
  | negSucc n => exact (L.isZero_of_isStrictlyGE 0 _ (Int.negSucc_lt_zero n)).eq_of_src _ _
  | ofNat n =>
    have s := congrArg (fun x : strictPart (portion L) (down T) 0 => x.val n n) e
    change GLCAmitsurBarCycles.diagonal (restrict f) n n =
      GLCAmitsurBarCycles.diagonal (restrict g) n n at s
    rw [GLCAmitsurBarCycles.diagonal_apply,GLCAmitsurBarCycles.diagonal_apply] at s
    exact s

/-- The double is a genuine nonzero incoming boundary. Omitting the
degree −2 column would incorrectly distinguish it from the constant loop. -/
theorem essential :
    ∃ u : strictPart (portion L) (portion T) (-2),
      vertical (oddD (-2)) u.val = (odd 0).val - (odd (v+v)).val ∧
      vertical (oddD (-2)) u.val ≠ 0 := by
  obtain ⟨u,h⟩ := (realize_eq T ε unital target_below _ _).mp boundary_eq
  refine ⟨u,h,?_⟩
  intro z
  have e : (odd 0).val - (odd (v+v)).val = 0 := h.symm.trans z
  exact twice_live (odd_injective (Subtype.ext (sub_eq_zero.mp e))).symm

end GLCAmitsurLongTest
