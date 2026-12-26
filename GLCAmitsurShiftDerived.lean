import GLCAmitsurShiftCycle

/-! Maps into the target shifted by −1. Only the original term T.X (−1)
must vanish. The two-term source makes any homotopy rigid in this degree. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace GLCAmitsurShift
open GLCAmitsurRoof GLCAmitsurWord GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  DerivedCategory
attribute [local instance] HasDerivedCategory.standard
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
variable {A : Type u} [CommRing A]
variable {U V : ModuleCat.{u} A} (a : U ⟶ V)

variable (T : ZCh A)

abbrev shifted := T⟦(-1 : ℤ)⟧

theorem sign : (shifted T).d 1 2 = -T.d 0 1 := by
  change ((-1 : ℤ).negOnePow) • T.d 0 1 = _
  simp

def liftSlot (v : slots a T) : P a ⟶ shifted T :=
  mkHomFromDouble r01 (by decide) 0 (show V ⟶ (shifted T).X 1 from v.val)
    (by rw [zero_comp]; exact v.property.1.symm)
    (by
      intro k h
      have e : k = 2 := (show (1:ℤ)+1 = k from h).symm
      subst k
      change v.val ≫ (shifted T).d 1 2 = 0
      rw [sign, Preadditive.comp_neg, v.property.2, neg_zero])

theorem lift_f (v : slots a T) : (liftSlot a T v).f 1 = (e₁ a).hom ≫ v.val :=
  mkHomFromDouble_f₁ _ _ _ _ _ _

variable (hT : IsZero (T.X (-1)))

include hT in
theorem rigid (f g : P a ⟶ shifted T) (h : Homotopy f g) : f = g := by
  have z : IsZero ((shifted T).X 0) := hT
  apply from_double_hom_ext
  · exact z.eq_of_tgt _ _
  · have e := h.comm 1
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 1 2 by decide), prevD_eq _ r01,
       double_d_eq_zero₀ a r01 1 2 (by decide), zero_comp, z.eq_of_tgt (h.hom 1 0) 0,
       zero_comp, zero_add, zero_add] at e
    exact e

def readSlot (hT : IsZero (T.X (-1))) (f : P a ⟶ shifted T) : slots a T :=
  ⟨(e₁ a).inv ≫ f.f 1, by
    constructor
    · have z := f.comm 0 1
      have h : IsZero ((shifted T).X 0) := hT
      rw [h.eq_of_tgt (f.f 0) 0, zero_comp, read_d, Category.assoc, Category.assoc] at z
      rw [← cancel_epi (e₀ a).hom, comp_zero]
      exact z.symm
    · have z := f.comm 1 2
      rw [double_d_eq_zero₀ a r01 1 2 (by decide), zero_comp, sign,
        Preadditive.comp_neg, neg_eq_zero] at z
      rw [Category.assoc]
      exact (congrArg (fun v => (e₁ a).inv ≫ v) z).trans comp_zero⟩

theorem lift_read (f : P a ⟶ shifted T) : liftSlot a T (readSlot a T hT f) = f := by
  apply from_double_hom_ext
  · exact (show IsZero ((shifted T).X 0) from hT).eq_of_tgt _ _
  · rw [lift_f]; exact Iso.hom_inv_id_assoc _ _

variable [Projective U] [Projective V] [Mono a]

def slotEquiv (hT : IsZero (T.X (-1))) : slots a T ≃ (Q.obj (P a) ⟶ Q.obj (shifted T)) :=
  Equiv.ofBijective (fun v => Q.map (liftSlot a T v)) (by
    constructor
    · intro v w e
      obtain ⟨h⟩ := (detected a _ _).mp e
      have z := congrArg (fun x => x.f 1) (rigid a T hT _ _ h)
      dsimp only at z
      rw [lift_f, lift_f] at z
      exact Subtype.ext ((cancel_epi (e₁ a).hom).mp z)
    · intro b
      obtain ⟨f,rfl⟩ := represented a b
      exact ⟨readSlot a T hT f, by dsimp; rw [lift_read]⟩)

def shiftHom (hT : IsZero (T.X (-1))) :
    slots a T ≃ (Q.obj (quotientObject a) ⟶ (Q.obj T)⟦(-1:ℤ)⟧) :=
  (slotEquiv a T hT).trans (Iso.homCongr (denominatorIso a) ((Q.commShiftIso (-1:ℤ)).app T))

theorem shiftHom_apply (v : slots a T) :
    shiftHom a T hT v = (denominatorIso a).inv ≫ Q.map (liftSlot a T v) ≫
      ((Q.commShiftIso (-1:ℤ)).app T).hom := rfl

theorem shiftHom_add (v w : slots a T) :
    shiftHom a T hT (v+w) = shiftHom a T hT v + shiftHom a T hT w := by
  have e : liftSlot a T (v+w) = liftSlot a T v + liftSlot a T w := by
    apply from_double_hom_ext
    · exact (show IsZero ((shifted T).X 0) from hT).eq_of_tgt _ _
    · rw [HomologicalComplex.add_f_apply, lift_f, lift_f, lift_f]
      exact Preadditive.comp_add _ _ _ _ v.val w.val
  rw [shiftHom_apply, shiftHom_apply, shiftHom_apply, e, Q.map_add,
    Preadditive.add_comp, Preadditive.comp_add]

end
end GLCAmitsurShift
