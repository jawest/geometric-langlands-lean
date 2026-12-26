import GLCAmitsurLowerNatural

/-! Iterating the signed shift on strict Hom of nonnegative portions.
Only the slots actually crossed by the shifts have to vanish. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurWord GLCAmitsurRoof
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurAll
variable {A : Type u} [CommRing A]
open GLCAmitsurLong

def Gap (T : ZCh A) (n : ℕ) : Prop :=
  ∀ i : ℤ, -(n:ℤ) ≤ i → i < 0 → IsZero (T.X i)

variable {T L M : ZCh A} {n : ℕ}

theorem Gap.first (h : Gap T (n+1)) : IsZero (T.X (-1)) :=
  h _ (by omega) (by decide)

theorem Gap.tail (h : Gap T (n+1)) : Gap (T⟦(-1:ℤ)⟧) n :=
  fun i lo hi => h (i + -1) (by omega) (by omega)

theorem Gap.shorter (h : Gap T (n+1)) : Gap T n :=
  fun i lo hi => h i (by omega) hi

theorem of_connective (T : ZCh A) [T.IsStrictlyGE 0] (n : ℕ) : Gap T n :=
  fun i _ hi => T.isZero_of_isStrictlyGE 0 i hi

def tower (T : ZCh A) : ℕ → ZCh A
  | 0 => T
  | n+1 => tower (T⟦(-1:ℤ)⟧) n

def align (T : ZCh A) : ∀ n : ℕ, tower T n ≅ T⟦-(n:ℤ)⟧
  | 0 => ((shiftFunctorZero' (ZCh A) (-(0:ℤ)) (by decide)).app T).symm
  | n+1 => align (T⟦(-1:ℤ)⟧) n ≪≫
      ((shiftFunctorAdd' (ZCh A) (-1:ℤ) (-(n:ℤ)) (-(↑(n+1:ℕ):ℤ)) (by omega)).app T).symm

theorem tower_below (h : Gap T (n+1)) : IsZero ((tower T n).X (-1)) := by
  induction n generalizing T with
  | zero => exact h.first
  | succ n ih => exact ih h.tail

abbrev strict (L T : ZCh A) := strictHom (portion L) (portion T)

/-- A single step valid at arbitrary cohomological degree, including all
incoming boundaries. -/
def step (L T : ZCh A) (h : IsZero (T.X (-1))) (n : ℕ) :
    (strict L (T⟦(-1:ℤ)⟧)).homology (-(n:ℤ)) ≅
      (strict L T).homology (-(↑(n+1:ℕ):ℤ)) :=
  (homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ) (-(n:ℤ))).mapIso
    (lowerComplex (portion L) T h) ≪≫
  (CochainComplex.ShiftSequence.shiftIso (ModuleCat.{u} A) (-1)
    (-(n:ℤ)) (-(↑(n+1:ℕ):ℤ)) (by omega)).app _

theorem step_natural (r : L ⟶ M) (h : IsZero (T.X (-1))) (n : ℕ) :
    homologyMap (act r (T⟦(-1:ℤ)⟧)) (-(n:ℤ)) ≫ (step L T h n).hom =
      (step M T h n).hom ≫ homologyMap (act r T) (-(↑(n+1:ℕ):ℤ)) := by
  let s := CochainComplex.ShiftSequence.shiftIso (ModuleCat.{u} A) (-1)
    (-(n:ℤ)) (-(↑(n+1:ℕ):ℤ)) (by omega)
  have e : homologyMap ((shiftFunctor _ (-1:ℤ)).map (act r T)) (-(n:ℤ)) ≫ (s.app _).hom =
      (s.app _).hom ≫ homologyMap (act r T) (-(↑(n+1:ℕ):ℤ)) :=
    s.hom.naturality (act r T)
  change _ ≫ homologyMap _ (-(n:ℤ)) ≫ (s.app _).hom =
    (homologyMap _ (-(n:ℤ)) ≫ (s.app _).hom) ≫ _
  rw [← Category.assoc, ← homologyMap_comp, lower_natural, homologyMap_comp,
    Category.assoc, e, Category.assoc]

def iterate (L T : ZCh A) : ∀ (n : ℕ) (_ : Gap T n),
    (strict L (tower T n)).homology 0 ≅ (strict L T).homology (-(n:ℤ))
  | 0, _ => Iso.refl _
  | n+1, h => iterate L (T⟦(-1:ℤ)⟧) n h.tail ≪≫ step L T h.first n

theorem iterate_natural (r : L ⟶ M) (h : Gap T n) :
    homologyMap (act r (tower T n)) 0 ≫ (iterate L T n h).hom =
      (iterate M T n h).hom ≫ homologyMap (act r T) (-(n:ℤ)) := by
  induction n generalizing T with
  | zero => simp only [iterate, tower, Iso.refl_hom, Category.id_comp, Category.comp_id,
      Nat.cast_zero,neg_zero]; rfl
  | succ n ih =>
    simp only [iterate, tower, Iso.trans_hom]
    rw [← Category.assoc, ih h.tail, Category.assoc, step_natural, Category.assoc]

end GLCAmitsurAll
