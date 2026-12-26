import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-! Lifting a denominator out of a two-term projective resolution.
All localizations below use the ordinary unbounded derived category. -/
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


abbrev ZCh (A : Type u) [CommRing A] := CochainComplex (ModuleCat.{u} A) ℤ
abbrev r01 : (ComplexShape.up ℤ).Rel 0 1 := rfl
abbrev P : ZCh A := double a r01
abbrev e₀ : (P a).X 0 ≅ U := doubleXIso₀ a r01
abbrev e₁ : (P a).X 1 ≅ V := doubleXIso₁ a r01 (by decide)

theorem read_d : (P a).d 0 1 = (e₀ a).hom ≫ a ≫ (e₁ a).inv :=
  double_d a r01 (by decide)

variable {Y : ZCh A}

/-- Only the entry 1→0 is required when the target vanishes below 0. -/
def oneStep (v : V ⟶ Y.X 0) (i j : ℤ) (_ : (ComplexShape.up ℤ).Rel j i) :
    (P a).X i ⟶ Y.X j := by
  by_cases h : i = 1 ∧ j = 0
  · exact eqToHom (congrArg (P a).X h.1) ≫ (e₁ a).hom ≫ v ≫ eqToHom (congrArg Y.X h.2.symm)
  · exact 0

def track (f g : P a ⟶ Y) (v : V ⟶ Y.X 0)
    (h₀ : f.f 0 - g.f 0 = (e₀ a).hom ≫ a ≫ v)
    (h₁ : f.f 1 - g.f 1 = (e₁ a).hom ≫ v ≫ Y.d 0 1) : Homotopy f g := by
  apply Homotopy.equivSubZero.invFun
  have h : f - g = Homotopy.nullHomotopicMap' (C := P a) (D := Y) (oneStep a v) := by
    apply from_double_hom_ext
    · rw [HomologicalComplex.sub_f_apply, h₀,
        Homotopy.nullHomotopicMap'_f (show (ComplexShape.up ℤ).Rel (-1) 0 by decide) r01]
      simp [oneStep, read_d]
    · rw [HomologicalComplex.sub_f_apply, h₁,
        Homotopy.nullHomotopicMap'_f r01 (show (ComplexShape.up ℤ).Rel 1 2 by decide)]
      simp [oneStep]
  rw [h]
  exact Homotopy.nullHomotopy' _

theorem primitive (Z : ZCh A) {L : ModuleCat.{u} A} [Projective L]
    (x : L ⟶ Z.cycles 1) (h : x ≫ Z.homologyπ 1 = 0) :
    ∃ y : L ⟶ Z.X 0, y ≫ Z.d 0 1 = x ≫ Z.iCycles 1 := by
  let S := ShortComplex.mk (Z.toCycles 0 1) (Z.homologyπ 1) (Z.toCycles_comp_homologyπ 0 1)
  have t : S.Exact := S.exact_of_g_is_cokernel (Z.homologyIsCokernel 0 1 (ComplexShape.prev_eq' _ r01))
  refine ⟨t.liftFromProjective x h, ?_⟩
  rw [← Z.toCycles_i 0 1, ← Category.assoc]
  exact congrArg (· ≫ Z.iCycles 1) (t.liftFromProjective_comp x h)

variable [Projective U] [Projective V] [Mono a]

theorem split_denominator {Z : ZCh A} (s : Z ⟶ P a) [QuasiIso s] :
    ∃ t : P a ⟶ Z, Nonempty (Homotopy (t ≫ s) (𝟙 (P a))) := by
  haveI : IsIso (homologyMap s 1) := (quasiIsoAt_iff_isIso_homologyMap s 1).mp inferInstance
  let p := (P a).liftCycles (i := 1) (e₁ a).inv 2
    (ComplexShape.next_eq' _ (show (ComplexShape.up ℤ).Rel 1 2 by decide))
    (by rw [double_d_eq_zero₀ a r01 1 2 (by decide), comp_zero])
  have pi : p ≫ (P a).iCycles 1 = (e₁ a).inv := liftCycles_i _ _ _ _ _
  let x := Projective.factorThru (p ≫ (P a).homologyπ 1 ≫ inv (homologyMap s 1)) (Z.homologyπ 1)
  have xp : x ≫ Z.homologyπ 1 = p ≫ (P a).homologyπ 1 ≫ inv (homologyMap s 1) :=
    Projective.factorThru_comp _ _
  have ap : a ≫ p = (e₀ a).inv ≫ (P a).toCycles 0 1 := by
    rw [← cancel_mono ((P a).iCycles 1), Category.assoc, pi, Category.assoc,
      toCycles_i, read_d, Iso.inv_hom_id_assoc]
  obtain ⟨y,hy⟩ := primitive Z (a ≫ x) (by
    rw [Category.assoc, xp, ← Category.assoc, ap, Category.assoc,
      ← Category.assoc ((P a).toCycles 0 1), toCycles_comp_homologyπ, zero_comp, comp_zero])
  obtain ⟨v,hv⟩ := primitive (P a) (x ≫ cyclesMap s 1 - p) (by
    rw [Preadditive.sub_comp, Category.assoc, ← homologyπ_naturality, ← Category.assoc,
      xp, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, sub_self])
  rw [Preadditive.sub_comp, Category.assoc, cyclesMap_i, pi] at hv
  let t : P a ⟶ Z := mkHomFromDouble r01 (by decide) y (x ≫ Z.iCycles 1)
    (by rw [hy, Category.assoc]) (by intro k _; rw [Category.assoc, iCycles_d, comp_zero])
  have b : (t ≫ s).f 1 - HomologicalComplex.Hom.f (𝟙 (P a)) 1 = (e₁ a).hom ≫ v ≫ (P a).d 0 1 := by
    rw [hv, Preadditive.comp_sub, Iso.hom_inv_id, HomologicalComplex.id_f,
      HomologicalComplex.comp_f, show t.f 1 = (e₁ a).hom ≫ x ≫ Z.iCycles 1 from
        mkHomFromDouble_f₁ _ _ _ _ _ _, Category.assoc, Category.assoc]
  refine ⟨t, ⟨track a _ _ v ?_ b⟩⟩
  haveI : Mono ((P a).d 0 1) := by rw [read_d]; infer_instance
  rw [← cancel_mono ((P a).d 0 1), Preadditive.sub_comp, (t ≫ s).comm,
    HomologicalComplex.Hom.comm (𝟙 (P a)), ← Preadditive.comp_sub, b]
  simp [read_d, Category.assoc]

end
end GLCAmitsurRoof
