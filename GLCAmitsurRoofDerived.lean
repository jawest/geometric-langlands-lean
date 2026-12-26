import GLCAmitsurRoofProjective

/-! Right fractions and the ordinary derived Hom of a two-term
resolution. Restriction to ℕ retains all maps and homotopies into
a target with zero degree −1. -/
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


open DerivedCategory
attribute [local instance] HasDerivedCategory.standard
variable {Y : ZCh A}

abbrev portion (X : ZCh A) := X.restriction ComplexShape.embeddingUpNat
abbrev restrict {X : ZCh A} (f : X ⟶ Y) := restrictionMap f ComplexShape.embeddingUpNat

theorem restrict_surj (f : portion (P a) ⟶ portion Y) :
    ∃ t : P a ⟶ Y, restrict t = f := by
  have c : f.f 0 ≫ Y.d 0 1 = (P a).d 0 1 ≫ f.f 1 := f.comm 0 1
  have z : f.f 1 ≫ Y.d 1 2 = 0 := by
    have t : f.f 1 ≫ Y.d 1 2 = (P a).d 1 2 ≫ f.f 2 := f.comm 1 2
    rw [t, double_d_eq_zero₀ a r01 1 2 (by decide), zero_comp]
  let t : P a ⟶ Y := mkHomFromDouble r01 (by decide) ((e₀ a).inv ≫ f.f 0)
    ((e₁ a).inv ≫ f.f 1) (by rw [Category.assoc, c, read_d, Category.assoc (e₀ a).hom,
      Category.assoc a, Iso.inv_hom_id_assoc]) (by
      intro k hk
      have e : k = 2 := (show (1:ℤ)+1 = k from hk).symm
      clear hk; subst k
      rw [Category.assoc, z, comp_zero])
  refine ⟨t, ?_⟩
  apply HomologicalComplex.hom_ext
  intro n
  change t.f (n : ℤ) = _
  by_cases h : n = 0
  · subst n
    change t.f 0 = _
    simp only [t, mkHomFromDouble_f₀, Iso.hom_inv_id_assoc]
  by_cases h' : n = 1
  · subst n
    change t.f 1 = _
    simp only [t, mkHomFromDouble_f₁, Iso.hom_inv_id_assoc]
  exact (isZero_double_X a r01 (n : ℤ) (by omega) (by omega)).eq_of_src _ _

theorem track_iff (f g : P a ⟶ Y) (hY : IsZero (Y.X (-1))) :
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
          hY.eq_of_tgt (h.hom 0 (-1)) 0, zero_comp, add_zero] at z
        rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl), prevD_nat,
          (portion Y).shape 0 0 (by decide), comp_zero, add_zero]
        exact z
      | succ n =>
        rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel (n+1) (n+2) from rfl),
          prevD_eq _ (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)]
        have z := h.comm ((n : ℤ)+1)
        rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (n+1) (n+2) by change (n:ℤ)+1+1=n+2; omega),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel n (n+1) from rfl)] at z
        exact z
  · rintro ⟨h⟩
    let v : (P a).X 1 ⟶ Y.X 0 := h.hom 1 0
    refine ⟨track a f g ((e₁ a).inv ≫ v) ?_ ?_⟩
    · have z := h.comm 0
      rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl), prevD_nat,
        (portion Y).shape 0 0 (by decide), comp_zero, add_zero] at z
      change f.f 0 = (P a).d 0 1 ≫ v + g.f 0 at z
      rw [z, add_sub_cancel_right, read_d, Category.assoc, Category.assoc]
    · have z := h.comm 1
      rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 1 2 from rfl),
        prevD_eq _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl)] at z
      change f.f 1 = (P a).d 1 2 ≫ (show (P a).X 2 ⟶ Y.X 1 from h.hom 2 1) + v ≫ Y.d 0 1 + g.f 1 at z
      rw [double_d_eq_zero₀ a r01 1 2 (by decide), zero_comp, zero_add] at z
      rw [z, add_sub_cancel_right, Category.assoc, Iso.hom_inv_id_assoc]

variable [Projective U] [Projective V] [Mono a]

theorem represented (b : Q.obj (P a) ⟶ Q.obj Y) :
    ∃ t : P a ⟶ Y, Q.map t = b := by
  obtain ⟨Z,s,hs,g,rfl⟩ := right_fac b
  haveI : QuasiIso s := (isIso_Q_map_iff_quasiIso _ s).mp hs
  obtain ⟨t,⟨h⟩⟩ := split_denominator a s
  have e : Q.map (t ≫ s) = Q.map (𝟙 (P a)) :=
    HomologicalComplexUpToQuasiIso.Q_map_eq_of_homotopy h
  rw [Q.map_comp, Q.map_id] at e
  exact ⟨t ≫ g, by rw [Q.map_comp, show Q.map t = inv (Q.map s) from by rw [← Category.comp_id (Q.map t), ← IsIso.hom_inv_id (Q.map s), ← Category.assoc, e, Category.id_comp]]⟩

theorem detected (f g : P a ⟶ Y) : Q.map f = Q.map g ↔ Nonempty (Homotopy f g) := by
  refine ⟨?_, fun ⟨h⟩ => HomologicalComplexUpToQuasiIso.Q_map_eq_of_homotopy h⟩
  intro e
  let H := HomotopyCategory.quotient (ModuleCat.{u} A) (ComplexShape.up ℤ)
  obtain ⟨Z,s,hs,b⟩ := (MorphismProperty.map_eq_iff_precomp Qh
    (HomotopyCategory.quasiIso _ _) (H.map f) (H.map g)).mp e
  obtain ⟨Z,rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
  obtain ⟨s,rfl⟩ := H.map_surjective s
  haveI : QuasiIso s := (isIso_Q_map_iff_quasiIso _ s).mp ((isIso_Qh_map_iff _).mpr hs)
  obtain ⟨t,⟨h⟩⟩ := split_denominator a s
  have r : H.map t ≫ H.map s = 𝟙 _ := by
    rw [← H.map_comp, show H.map (t ≫ s) = H.map (𝟙 _) from
      HomotopyCategory.eq_of_homotopy _ _ h, H.map_id]
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩
  have q := congrArg (fun v => H.map t ≫ v) b
  simpa only [← Category.assoc, r, Category.id_comp] using q

end
end GLCAmitsurRoof
