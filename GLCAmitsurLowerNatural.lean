import GLCAmitsurLower

/-! Source naturality on the actual shifted cochains and their H⁰ classes. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurWord GLCAmitsurRoof
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurLong
variable {A : Type u} [CommRing A]
open GLCAmitsurBounded GLCAmitsurBarCycles GLCAmitsurBarScalar
variable {L M : ZCh A} (r : L ⟶ M) (T : ZCh A)

abbrev act := strictChange (restrict r) (𝟙 (portion T))

theorem lower_natural (h₁ : IsZero (T.X (-1))) :
    act r (T⟦(-1:ℤ)⟧) ≫ (lowerComplex (portion L) T h₁).hom =
      (lowerComplex (portion M) T h₁).hom ≫ (shiftFunctor _ (-1:ℤ)).map (act r T) := by
  apply HomologicalComplex.hom_ext
  intro d
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext m n
  change ((restrict r).f m ≫ (x.val m (n+1) ≫ 𝟙 _)) ≫ (slot T n).hom =
    (restrict r).f m ≫ ((x.val m (n+1) ≫ (slot T n).hom) ≫ 𝟙 _)
  rw [Category.comp_id, Category.comp_id, Category.assoc]

def lowerH (L : ZCh A) (T : ZCh A) (h₁ : IsZero (T.X (-1))) :
    (strictHom (portion L) (down T)).homology 0 ≅
      (strictHom (portion L) (portion T)).homology (-1) :=
  (homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).mapIso
    (lowerComplex (portion L) T h₁) ≪≫
    (CochainComplex.ShiftSequence.shiftIso (ModuleCat.{u} A) (-1) 0 _ (add_zero _)).app _

theorem lowerH_natural (h₁ : IsZero (T.X (-1))) :
    homologyMap (act r T) (-1) ≫ (lowerH L T h₁).inv =
    (lowerH M T h₁).inv ≫ homologyMap (act r (T⟦(-1:ℤ)⟧)) 0 := by
  rw [← cancel_mono (lowerH L T h₁).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← cancel_epi (lowerH M T h₁).hom, ← Category.assoc, ← Category.assoc, Iso.hom_inv_id,
    Category.id_comp]
  let s := CochainComplex.ShiftSequence.shiftIso (ModuleCat.{u} A) (-1) 0 _ (add_zero _)
  have e : (s.app _).hom ≫ homologyMap (act r T) (-1) =
      homologyMap ((shiftFunctor _ (-1:ℤ)).map (act r T)) 0 ≫ (s.app _).hom :=
    (s.hom.naturality (act r T)).symm
  change (homologyMap _ 0 ≫ (s.app _).hom) ≫ _ = _ ≫ homologyMap _ 0 ≫ (s.app _).hom
  rw [Category.assoc,e,← Category.assoc,← homologyMap_comp,← lower_natural,
    homologyMap_comp, Category.assoc]

theorem strict_natural (f : M ⟶ T) :
    homologyMap (act r T) 0 (strictClass (restrict f)) = strictClass (restrict (r ≫ f)) := by
  apply GLCAmitsurBarScalar.natural (act r T) (diagonalCycle (restrict f))
    (diagonalCycle (restrict (r ≫ f)))
  apply Subtype.ext
  funext m n
  change (restrict r).f m ≫ (diagonal (restrict f) m n ≫ 𝟙 _) =
    diagonal (restrict (r ≫ f)) m n
  rw [Category.comp_id]
  by_cases h : m = n
  · subst n; rw [diagonal_apply,diagonal_apply]; rfl
  · simp [diagonal,h]

end GLCAmitsurLong
