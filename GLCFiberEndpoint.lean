import GLCFiberPrism
import GLCRightCone

/-! # The triangle comparison is a simplicial homotopy equivalence over the base -/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite CochainComplex
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.FiberCone
open PathExtension SimplicialModule EndpointPath
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
variable (K : CochainComplex A ℤ) {F G : CochainComplex A ℤ}
variable (f : F ⟶ G) [HomologicalComplex.HasHomotopyCofiber f]

def endpointComparison : underlying (mappingModule k K (obj f)) ⟶ endpointFiber k K f :=
  toFiber (mappingModule k K G) (underlyingMap (push k K (π f)))
    (underlyingMap (witness f k K) ≫ EndpointPath.compare (mappingModule k K G) (linearHomComplex k K G) (projection (linearHomComplex k K G)))
    (by rw [Category.assoc, compare_last]; exact (sset_pullback f k K).w)

theorem endpointComparison_fst :
    endpointComparison k K f ≫ pullback.fst _ _ =
      underlyingMap (push k K (π f)) :=
  pullback.lift_fst _ _ _

theorem endpointComparison_snd :
    endpointComparison k K f ≫ pullback.snd _ _ =
      underlyingMap (witness f k K) ≫ EndpointPath.compare (mappingModule k K G) (linearHomComplex k K G) (projection (linearHomComplex k K G)) :=
  pullback.lift_snd _ _ _

private theorem coneSquare :
    IsPullback (underlyingMap (push k K (π f))) (underlyingMap (witness f k K))
      (underlyingMap (push k K f)) (underlyingMap (projection (linearHomComplex k K G))) :=
  sset_pullback f k K

/-- Lift the standard path by the signed prism and use the actual
mapping-cone pullback to recover a map into the shifted cone. -/
def endpointInverse : endpointFiber k K f ⟶ underlying (mappingModule k K (obj f)) :=
  (coneSquare k K f).lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ inverse (linearHomComplex k K G))
    (by rw [Category.assoc, inverse_projection]; exact pullback.condition)

theorem endpointInverse_fst :
    endpointInverse k K f ≫ underlyingMap (push k K (π f)) =
      pullback.fst _ _ := (coneSquare k K f).lift_fst _ _ _

theorem endpointInverse_snd :
    endpointInverse k K f ≫ underlyingMap (witness f k K) =
      pullback.snd _ _ ≫ inverse (linearHomComplex k K G) :=
  (coneSquare k K f).lift_snd _ _ _

/-- Second composite homotopic to the identity over the same base. -/
def endpointRightHomotopy :
    OverHomotopy (pullback.fst (underlyingMap (push k K f)) (last (mappingModule k K G)))
      (endpointInverse k K f ≫ endpointComparison k K f) := by
    have h₁ : (endpointInverse k K f ≫ endpointComparison k K f) ≫ pullback.fst _ _ =
        pullback.fst _ _ := by
      rw [Category.assoc, endpointComparison_fst, endpointInverse_fst]
    have h₂ : (endpointInverse k K f ≫ endpointComparison k K f) ≫ pullback.snd _ _ =
        pullback.snd _ _ ≫ inverse (linearHomComplex k K G) ≫
          EndpointPath.compare (mappingModule k K G) (linearHomComplex k K G) (projection (linearHomComplex k K G)) := by
      rw [Category.assoc, endpointComparison_snd, ← Category.assoc, endpointInverse_snd,
        Category.assoc]
    exact (rightHomotopy (linearHomComplex k K G)).baseChange
      (IsPullback.of_hasPullback (underlyingMap (push k K f)) (last (mappingModule k K G))) _
      h₁ h₂

/-- The prism inverse recovers the original map into the shifted cone in all degrees. -/
theorem coneMap_inverse :
    coneMap k K f ≫ endpointInverse k K f = 𝟙 _ := by
  have sq : IsPullback (underlyingMap (push k K (π f)))
      (underlyingMap (witness f k K)) (underlyingMap (push k K f))
      (underlyingMap (projection (linearHomComplex k K G))) := sset_pullback f k K
  apply sq.hom_ext
  · rw [Category.assoc, endpointInverse_fst, coneMap_fst, Category.id_comp]
  rw [Category.assoc, endpointInverse_snd, ← Category.assoc, Category.id_comp]
  apply inverse_eq
  · erw [← sq.w, Category.assoc, ← pullback.condition, ← Category.assoc, coneMap_fst]
  intro n x
  erw [coneMap_run k K f]
  exact (whisker_prism k K f x).trans (witness_read f k K x).symm

private abbrev fst (a : F ⟶ G) := pullback.fst (underlyingMap (push k K a))
  (last (mappingModule k K G))
private abbrev snd (a : F ⟶ G) := pullback.snd (underlyingMap (push k K a))
  (last (mappingModule k K G))

/-- Subtraction of paths gives a homotopy over the base from the
reverse composite to the identity. -/
def reverseCylinder : OverHomotopy (fst k K f) (endpointInverse k K f ≫ coneMap k K f) := by
  let P := endpointFiber k K f
  let p := fst k K f
  let q := snd k K f
  let g := endpointInverse k K f
  let a := coneMap k K f

  let e := endpointRightHomotopy k K f
  let h := ((g ≫ a) ▷ I) ≫ e.hom
  have ga : (g ≫ a) ≫ p = p := by
    rw [Category.assoc, coneMap_fst, endpointInverse_fst]
  have ho : h ≫ p = hold P ≫ p := by
    rw [Category.assoc, e.over, ← Category.assoc,
      show ((g ≫ a) ▷ I) ≫ hold _ = hold P ≫ (g ≫ a) from rfl, Category.assoc, ga]
  have hs : endpoint P 0 ≫ h = endpoint P 0 ≫ e.hom := by
    rw [← Category.assoc, show endpoint P 0 ≫ ((g ≫ a) ▷ I) = (g ≫ a) ≫ endpoint _ 0 from rfl,
      Category.assoc, e.start]
    change (g ≫ a) ≫ g ≫ _ = _
    rw [Category.assoc, ← Category.assoc a, coneMap_inverse, Category.id_comp]
  have ht : endpoint P 1 ≫ h = g ≫ a := by
    rw [← Category.assoc, show endpoint P 1 ≫ ((g ≫ a) ▷ I) = (g ≫ a) ≫ endpoint _ 1 from rfl,
      Category.assoc, e.finish, Category.comp_id]
  let r := subtract (hold P ≫ (g ≫ a) ≫ q) (subtract (h ≫ q) (e.hom ≫ q))
  have eq : (hold P ≫ p) ≫ underlyingMap (push k K f) = r ≫ last (mappingModule k K G) := by
    have w : q ≫ last (mappingModule k K G) = p ≫ underlyingMap (push k K f) :=
      pullback.condition.symm
    unfold r
    rw [subtract_last, subtract_last]
    simp only [Category.assoc, w]
    rw [← Category.assoc h, ← Category.assoc e.hom, ho, e.over, diff_self, diff_zero,
      ← Category.assoc g, ← Category.assoc (g ≫ a), ga]
  refine ⟨toFiber _ (hold P ≫ p) r eq, ?_, ?_, toFiber_fst _ _ _ _⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, toFiber_fst, ga]
      rfl
    rw [Category.assoc, toFiber_snd]
    unfold r
    rw [pre_subtract, pre_subtract, ← Category.assoc _ h, hs, Category.assoc (endpoint _ _) e.hom,
      subtract_self, subtract_base]
    rfl
  · apply pullback.hom_ext
    · rw [Category.assoc, toFiber_fst, Category.id_comp]
      rfl
    rw [Category.assoc, toFiber_snd]
    unfold r
    rw [pre_subtract, pre_subtract, ← Category.assoc _ h, ht, ← Category.assoc _ e.hom,
      e.finish, Category.id_comp]
    exact subtract_cancel ((g ≫ a) ≫ q) q

end GLCFoundations.FiberCone
