import GLCAmitsurRoofDerived
import GLCAmitsurWordNatural

/-! H⁰ of the normalized word product on the resolved source computes
ordinary derived morphisms. Reduction to representatives is explicit. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace GLCAmitsurRoof
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
variable {A : Type u} [CommRing A]
variable {U V : ModuleCat.{u} A} (a : U ⟶ V)


open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurBarCycles GLCAmitsurBarScalar
  GLCAmitsurBarRetract GLCAmitsurWord DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable {X Y : Complex A}

def diagonalCycle (f : X ⟶ Y) : LinearMap.ker (segment (strictHom X Y)).g.hom := by
  let x : strictPart X Y 0 := ⟨diagonal f, by
    intro m n e; exact dif_neg (show m ≠ n by omega)⟩
  refine ⟨x, ?_⟩
  apply LinearMap.mem_ker.mpr
  change (strictHom X Y).d 0 (0+1) x = 0
  rw [strict_d]
  apply (strict_closed_iff x).mpr
  refine ⟨f,rfl,?_⟩
  intro y h
  apply HomologicalComplex.hom_ext
  intro m
  rw [← diagonal_apply y m,h]
  exact diagonal_apply f m

def strictClass (f : X ⟶ Y) : (strictHom X Y).homology 0 :=
  (hIso (strictHom X Y)).inv ((segment (strictHom X Y)).moduleCatHomologyπ (diagonalCycle f))

theorem strict_surjective : Function.Surjective (strictClass (X := X) (Y := Y)) := by
  intro z
  let S := segment (strictHom X Y)
  let e := hIso (strictHom X Y)
  obtain ⟨x,h⟩ := (ModuleCat.epi_iff_surjective S.moduleCatHomologyπ).mp inferInstance (e.hom z)
  have c : (strictHom X Y).d 0 (0+1) x.val = 0 := LinearMap.mem_ker.mp x.property
  rw [strict_d] at c
  obtain ⟨f,hf,_⟩ := (strict_closed_iff (X := X) (Y := Y) x.val).mp c
  have t : diagonalCycle f = x := Subtype.ext (Subtype.ext hf)
  refine ⟨f, ?_⟩
  change e.inv (S.moduleCatHomologyπ (diagonalCycle f)) = z
  rw [t,h]
  exact GLCAmitsurAugmentation.apply_comp_eq e.hom_inv_id z

theorem strict_eq (f g : X ⟶ Y) :
    strictClass f = strictClass g ↔ Nonempty (Homotopy f g) := by
  rw [strictClass, strictClass, segment_eq]
  have b (x : strictPart X Y (-1)) :
      (segment (strictHom X Y)).f x = (diagonalCycle f).val - (diagonalCycle g).val ↔
        vertical true x.val = diagonal f - diagonal g := by
    change (strictHom X Y).d (-1) (-1+1) x = _ ↔ _
    rw [strict_d, Subtype.ext_iff]
    rfl
  constructor
  · rintro ⟨x,hx⟩
    have h := (b x).mp hx
    have s : Supported (-1) x.val := x.property
    refine ⟨⟨x.val, ?_, ?_⟩⟩
    · intro i j e
      change j+1 ≠ i at e
      exact s _ _ (by omega)
    · intro m
      rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel m (m+1) from rfl), prevD_nat]
      have z := congrFun (congrFun h m) m
      rw [Pi.sub_apply, Pi.sub_apply, diagonal_apply, diagonal_apply] at z
      rw [add_comm (_ ≫ _) (_ ≫ _)]
      exact sub_eq_iff_eq_add.mp z.symm
  · rintro ⟨h⟩
    let x : strictPart X Y (-1) := ⟨h.hom, by
      intro i j e; exact h.zero _ _ (show j+1 ≠ i by omega)⟩
    exact ⟨x, (b x).mpr (track_vertical h)⟩

variable {B : Type u} [CommRing B] [Algebra A B]
variable (ε : B →ₗ[A] A) (hε : ε 1 = 1)
variable (T : ZCh A)
abbrev HWord (B : Type u) [CommRing B] [Algebra A B] :=
  (productHom B (portion (P a)) (portion T)).homology 0

def wordClass (f : P a ⟶ T) : HWord a T B :=
  (cohomologyIso (portion (P a)) (portion T) ε hε 0).hom (strictClass (restrict f))

include hε in
theorem word_surjective : Function.Surjective (wordClass a ε hε T) := by
  intro z
  let e := cohomologyIso (portion (P a)) (portion T) ε hε 0
  obtain ⟨f,hf⟩ := strict_surjective (X := portion (P a)) (Y := portion T) (e.inv z)
  obtain ⟨t,rfl⟩ := restrict_surj a f
  refine ⟨t, ?_⟩
  change e.hom (strictClass (restrict t)) = z
  rw [hf]
  exact GLCAmitsurAugmentation.apply_comp_eq e.inv_hom_id z

variable [Projective U] [Projective V] [Mono a]
variable (hT : IsZero (T.X (-1)))
include hT hε in
theorem word_eq (f g : P a ⟶ T) : wordClass a ε hε T f = wordClass a ε hε T g ↔
    Q.map f = Q.map g := by
  let e := cohomologyIso (portion (P a)) (portion T) ε hε 0
  have m := (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  change e.hom (strictClass (restrict f)) = e.hom (strictClass (restrict g)) ↔ _
  rw [m.eq_iff, strict_eq, detected, track_iff a f g hT]

/-- The actual comparison on H⁰, characterized on all chain representatives. -/
def derived (hT : IsZero (T.X (-1))) :
    HWord a T B ≃ (Q.obj (P a) ⟶ Q.obj T) where
  toFun x := Q.map (word_surjective a ε hε T x).choose
  invFun y := wordClass a ε hε T (represented a y).choose
  left_inv x := by
    refine Eq.trans ?_ (word_surjective a ε hε T x).choose_spec
    apply (word_eq a ε hε T hT _ _).mpr
    exact (represented a _).choose_spec
  right_inv y := by
    refine Eq.trans ?_ (represented a y).choose_spec
    apply (word_eq a ε hε T hT _ _).mp
    exact (word_surjective a ε hε T _).choose_spec

theorem derived_apply (f : P a ⟶ T) :
    derived a ε hε T hT (wordClass a ε hε T f) = Q.map f :=
  (word_eq a ε hε T hT _ f).mp (word_surjective a ε hε T _).choose_spec

/-- The good truncation, supported from degree 1, represents the
cokernel of the monomorphism. The fraction denominator is canonical. -/
abbrev quotientObject := (P a).truncGE 1
abbrev denominator : P a ⟶ quotientObject a := (P a).πTruncGE 1

omit [Projective U] [Projective V] in
theorem denominator_quasi : QuasiIso (denominator a) := by
  rw [denominator, CochainComplex.quasiIso_πTruncGE_iff, CochainComplex.isGE_iff]
  intro i hi
  by_cases h : i = 0
  · subst i
    rw [exactAt_iff' (P a) (-1) 0 1 (ComplexShape.prev_eq' _ (by decide))
      (ComplexShape.next_eq' _ r01)]
    apply (ShortComplex.exact_iff_mono _ (show (P a).d (-1) 0 = 0 from
      double_d_eq_zero₀ _ _ _ _ (by decide))).mpr
    change Mono ((P a).d 0 1)
    rw [read_d]
    infer_instance
  · apply ShortComplex.exact_of_isZero_X₂
    exact isZero_double_X a r01 i h (by omega)

omit [Projective U] [Projective V] in
def denominatorIso : Q.obj (P a) ≅ Q.obj (quotientObject a) := by
  haveI := denominator_quasi a
  exact asIso (Q.map (denominator a))

def resolved (hT : IsZero (T.X (-1))) :
    HWord a T B ≃ (Q.obj (quotientObject a) ⟶ Q.obj T) :=
  (derived a ε hε T hT).trans
    (Iso.homCongr (denominatorIso a) (Iso.refl _))

theorem resolved_apply (f : P a ⟶ T) :
    resolved a ε hε T hT (wordClass a ε hε T f) =
      (denominatorIso a).inv ≫ Q.map f := by
  change (denominatorIso a).inv ≫ derived a ε hε T hT (wordClass a ε hε T f) ≫ 𝟙 _ = _
  rw [derived_apply, Category.comp_id]

omit [Projective U] [Projective V] [Mono a] in
include hε in
theorem word_zero : wordClass a ε hε T 0 = 0 := by
  have z : diagonalCycle (restrict (0 : P a ⟶ T)) = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    change diagonal (restrict (0 : P a ⟶ T)) = 0
    funext i j
    by_cases h : i = j
    · subst j; rw [diagonal_apply]; rfl
    · exact dif_neg h
  simp only [wordClass, strictClass, z, map_zero]

theorem resolved_zero : resolved a ε hε T hT 0 = 0 := by
  rw [← word_zero a ε hε T, resolved_apply, Q.map_zero, comp_zero]

end
end GLCAmitsurRoof
