import GLCBoundedDerived
import GLCAmitsurRoofWord

/-! For a bounded projective complex supported from zero, identify word
H⁰ with ordinary derived morphisms, including the action of a specified
denominator. The target only needs a zero term in degree −1. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open GLCAmitsurRoof GLCAmitsurWord GLCAmitsurBarCycles DerivedCategory
attribute [local instance] HasDerivedCategory.standard
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
namespace GLCAmitsurBounded
variable {A : Type u} [CommRing A] {L T : ZCh A} [L.IsStrictlyGE 0]

def prolong (f : portion L ⟶ portion T) : L ⟶ T where
  f i := match i with
    | .ofNat n => f.f n
    | .negSucc _ => 0
  comm' := by
    intro i j e
    change i+1 = j at e
    subst j
    cases i with
    | ofNat n => exact f.comm n (n+1)
    | negSucc n => exact (L.isZero_of_isStrictlyGE 0 _ (Int.negSucc_lt_zero n)).eq_of_src _ _

theorem restrict_prolong (f : portion L ⟶ portion T) : restrict (prolong f) = f := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

theorem tracks (f g : L ⟶ T) (hT : IsZero (T.X (-1))) :
    Nonempty (Homotopy f g) ↔ Nonempty (Homotopy (restrict f) (restrict g)) := by
  constructor
  · rintro ⟨h⟩
    refine ⟨⟨(fun i j => h.hom i j), ?_, ?_⟩⟩
    · intro i j e
      exact h.zero _ _ (by change j+1 ≠ i at e; change (j : ℤ)+1 ≠ i; omega)
    · intro n
      cases n with
      | zero =>
        have z := h.comm 0
        rw [dNext_eq _ r01, prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by decide),
          hT.eq_of_tgt (h.hom 0 (-1)) 0, zero_comp, add_zero] at z
        rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl), prevD_nat,
          (portion T).shape 0 0 (by decide), comp_zero, add_zero]
        exact z
      | succ n =>
        rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel (n+1) (n+2) from rfl),
          prevD_eq _ (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)]
        have z := h.comm ((n : ℤ)+1)
        rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (n+1) (n+2) by change (n:ℤ)+1+1=n+2; omega),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel n (n+1) from rfl)] at z
        exact z
  · rintro ⟨h⟩
    let u : ∀ i j, L.X i ⟶ T.X j := fun i j => match i,j with
      | .ofNat m, .ofNat n => h.hom m n
      | _, _ => 0
    refine ⟨⟨u,?_,?_⟩⟩
    · intro i j e
      cases i <;> cases j
      · rename_i m n
        exact h.zero m n (fun hmn => e (congrArg Int.ofNat hmn))
      all_goals rfl
    · intro i
      cases i with
      | negSucc n => exact (L.isZero_of_isStrictlyGE 0 _ (Int.negSucc_lt_zero n)).eq_of_src _ _
      | ofNat n =>
        cases n with
        | zero =>
          have z := h.comm 0
          rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl), prevD_nat,
            (portion T).shape 0 0 (by decide), comp_zero, add_zero] at z
          change f.f 0 = dNext (0:ℤ) u + prevD (0:ℤ) u + _
          rw [dNext_eq _ r01, prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by decide),
            show u 0 (-1) = 0 from rfl, zero_comp, add_zero]
          exact z
        | succ n =>
          have z := h.comm (n+1)
          rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel (n+1) (n+2) from rfl),
            prevD_eq _ (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)] at z
          change f.f ((n:ℤ)+1) = dNext ((n:ℤ)+1) u + prevD ((n:ℤ)+1) u + _
          rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (n+1) ((n+1)+1) from rfl),
            prevD_eq _ (show (ComplexShape.up ℤ).Rel n (n+1) from rfl)]
          exact z

variable {B : Type u} [CommRing B] [Algebra A B] (ε : B →ₗ[A] A) (hε : ε 1 = 1)
abbrev WordH (L T : ZCh A) (B : Type u) [CommRing B] [Algebra A B] :=
  (productHom B (portion L) (portion T)).homology 0

def word (ε : B →ₗ[A] A) (hε : ε 1 = 1) (f : L ⟶ T) : WordH L T B :=
  (cohomologyIso (portion L) (portion T) ε hε 0).hom (strictClass (restrict f))

omit [L.IsStrictlyGE 0] in
theorem word_add (f g : L ⟶ T) :
    word ε hε (f+g) = word ε hε f + word ε hε g := by
  have h : diagonalCycle (restrict (f+g)) = diagonalCycle (restrict f) + diagonalCycle (restrict g) := by
    apply Subtype.ext
    apply Subtype.ext
    change diagonal (restrict (f+g)) = diagonal (restrict f) + diagonal (restrict g)
    funext i j
    by_cases e : i = j
    · subst j; rw [Pi.add_apply, Pi.add_apply, diagonal_apply, diagonal_apply, diagonal_apply]; rfl
    · simp [diagonal,e]
  simp only [word, strictClass, h, map_add]

include hε in
theorem word_surj : Function.Surjective (word (L := L) (T := T) ε hε) := by
  intro z
  let e := cohomologyIso (portion L) (portion T) ε hε 0
  obtain ⟨f,hf⟩ := strict_surjective (X := portion L) (Y := portion T) (e.inv z)
  refine ⟨prolong f, ?_⟩
  change e.hom (strictClass (restrict (prolong f))) = z
  rw [restrict_prolong, hf]
  exact GLCAmitsurAugmentation.apply_comp_eq e.inv_hom_id z

variable (N : ℤ) [L.IsStrictlyLE N] (proj : ∀ i, Projective (L.X i))
  (hT : IsZero (T.X (-1)))

include hT N proj in
theorem word_eq (f g : L ⟶ T) :
    word ε hε f = word ε hε g ↔ Q.map f = Q.map g := by
  let e := cohomologyIso (portion L) (portion T) ε hε 0
  change e.hom (strictClass (restrict f)) = e.hom (strictClass (restrict g)) ↔ _
  rw [((ModuleCat.mono_iff_injective e.hom).mp inferInstance).eq_iff, strict_eq,
    GLCBoundedProjective.detected N proj, tracks f g hT]

def derived (ε : B →ₗ[A] A) (hε : ε 1 = 1) (N : ℤ) [L.IsStrictlyLE N]
    (proj : ∀ i, Projective (L.X i)) (hT : IsZero (T.X (-1))) :
    WordH L T B ≃+ (Q.obj L ⟶ Q.obj T) where
  toFun x := Q.map (word_surj ε hε x).choose
  invFun y := word ε hε (GLCBoundedProjective.represented N proj y).choose
  left_inv x := by
    refine Eq.trans ?_ (word_surj ε hε x).choose_spec
    apply (word_eq ε hε N proj hT _ _).mpr
    exact (GLCBoundedProjective.represented N proj _).choose_spec
  right_inv y := by
    refine Eq.trans ?_ (GLCBoundedProjective.represented N proj y).choose_spec
    apply (word_eq ε hε N proj hT _ _).mp
    exact (word_surj ε hε _).choose_spec
  map_add' x y := by
    rw [← Q.map_add]
    apply (word_eq ε hε N proj hT _ _).mp
    rw [word_add, (word_surj ε hε x).choose_spec, (word_surj ε hε y).choose_spec]
    exact (word_surj ε hε _).choose_spec

theorem derived_apply (f : L ⟶ T) : derived ε hε N proj hT (word ε hε f) = Q.map f :=
  (word_eq ε hε N proj hT _ f).mp (word_surj ε hε _).choose_spec

variable {S : ZCh A} (s : L ⟶ S) [QuasiIso s]

def roof (ε : B →ₗ[A] A) (hε : ε 1 = 1) (N : ℤ) [L.IsStrictlyLE N]
    (proj : ∀ i, Projective (L.X i)) (hT : IsZero (T.X (-1))) (s : L ⟶ S) [QuasiIso s] :
    WordH L T B ≃+ (Q.obj S ⟶ Q.obj T) where
  toEquiv := (derived ε hε N proj hT).toEquiv.trans
    (Iso.homCongr (asIso (Q.map s)) (Iso.refl _))
  map_add' x y := by
    change inv (Q.map s) ≫ derived ε hε N proj hT (x+y) ≫ 𝟙 _ =
      inv (Q.map s) ≫ derived ε hε N proj hT x ≫ 𝟙 _ +
      inv (Q.map s) ≫ derived ε hε N proj hT y ≫ 𝟙 _
    rw [map_add, Preadditive.add_comp, Preadditive.comp_add]

theorem roof_apply (f : L ⟶ T) :
    roof ε hε N proj hT s (word ε hε f) = inv (Q.map s) ≫ Q.map f := by
  change inv (Q.map s) ≫ derived ε hε N proj hT (word ε hε f) ≫ 𝟙 _ = _
  rw [derived_apply, Category.comp_id]

end GLCAmitsurBounded
