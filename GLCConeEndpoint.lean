import GLCPathInverse

/-! # The cone pullback maps to the standard endpoint-path fiber -/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite CochainComplex
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.MappingFiber
open PathExtension SimplicialModule EndpointPath
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
variable (T : CochainComplex A ℤ) {F G : CochainComplex A ℤ}
variable (f : F ⟶ G) [HomologicalComplex.HasHomotopyCofiber f]

abbrev endpointFiber (a : F ⟶ G) :=
  EndpointPath.fiber (mappingModule k F T) (underlyingMap (restrict k T a))

abbrev pathProjection (F : CochainComplex A ℤ) :
    paths (linearHomComplex k F T) ⟶ mappingModule k F T :=
  Abelian.DoldKan.Γ.map (ConnectiveFiber.projection (𝟙 (linearHomComplex k F T)))

def endpointComparison : underlying (mappingModule k (mappingCone f) T) ⟶ endpointFiber k T f :=
  toFiber (mappingModule k F T) (underlyingMap (restrict k T (mappingCone.inr f)))
    (underlyingMap (witness k T f) ≫ EndpointPath.compare _ _ (pathProjection k T F))
    (by rw [Category.assoc, compare_last]; exact (sset_pullback k T f).w)

theorem endpointComparison_fst :
    endpointComparison k T f ≫ pullback.fst _ _ =
      underlyingMap (restrict k T (mappingCone.inr f)) :=
  pullback.lift_fst _ _ _

theorem endpointComparison_snd :
    endpointComparison k T f ≫ pullback.snd _ _ =
      underlyingMap (witness k T f) ≫ EndpointPath.compare _ _ (pathProjection k T F) :=
  pullback.lift_snd _ _ _

/-- The full path coordinate after uncurrying equals the constant
composite restriction minus the previously constructed nullhomotopy. -/
theorem endpointComparison_run :
    run ((endpointComparison k T f ≫ pullback.snd _ _) ≫ incl (mappingModule k F T)) =
      diff (mappingModule k F T)
        (hold _ ≫ underlyingMap (restrict k T (mappingCone.inr f)) ≫ underlyingMap (restrict k T f))
        (restrictionHomotopy k T f) := by
  have h : underlyingMap (restrict k T (mappingCone.inr f)) ≫ underlyingMap (restrict k T f) =
      underlyingMap (witness k T f) ≫ underlyingMap (pathProjection k T F) :=
    (sset_pullback k T f).w
  rw [endpointComparison_snd, Category.assoc, run_pre, compare_run, cylinder, pre_diff, h]
  rfl

def endpointZero (S : SSet.{u}) : S ⟶ endpointFiber k T f :=
  toFiber _ (zeroOn (mappingModule k G T) S) (base _ S) (by
    rw [base_last]
    apply NatTrans.ext
    funext j x
    exact map_zero ((restrict k T f).app j).hom)

theorem endpointComparison_zero (S : SSet.{u}) :
    zeroOn (mappingModule k (mappingCone f) T) S ≫ endpointComparison k T f = endpointZero k T f S := by
  apply pullback.hom_ext
  · rw [Category.assoc, endpointComparison_fst, endpointZero, toFiber_fst]
    apply NatTrans.ext
    funext j x
    exact map_zero ((restrict k T (mappingCone.inr f)).app j).hom
  · rw [Category.assoc, endpointComparison_snd, endpointZero, toFiber_snd, ← Category.assoc]
    have h : zeroOn (mappingModule k (mappingCone f) T) S ≫ underlyingMap (witness k T f) =
        zeroOn (paths (linearHomComplex k F T)) S := by
      apply NatTrans.ext
      funext j x
      exact map_zero ((witness k T f).app j).hom
    rw [h, compare_base]

private theorem coneSquare :
    IsPullback (underlyingMap (restrict k T (mappingCone.inr f))) (underlyingMap (witness k T f))
      (underlyingMap (restrict k T f)) (underlyingMap (projection (linearHomComplex k F T))) :=
  sset_pullback k T f

/-- Lift the standard path by the signed prism and use the actual
mapping-cone pullback to recover a map out of the cone. -/
def endpointInverse : endpointFiber k T f ⟶ underlying (mappingModule k (mappingCone f) T) :=
  (coneSquare k T f).lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ inverse (linearHomComplex k F T))
    (by rw [Category.assoc, inverse_projection]; exact pullback.condition)

theorem endpointInverse_fst :
    endpointInverse k T f ≫ underlyingMap (restrict k T (mappingCone.inr f)) =
      pullback.fst _ _ := (coneSquare k T f).lift_fst _ _ _

theorem endpointInverse_snd :
    endpointInverse k T f ≫ underlyingMap (witness k T f) =
      pullback.snd _ _ ≫ inverse (linearHomComplex k F T) :=
  (coneSquare k T f).lift_snd _ _ _

theorem endpointInverse_zero (S : SSet.{u}) :
    endpointZero k T f S ≫ endpointInverse k T f =
      zeroOn (mappingModule k (mappingCone f) T) S := by
  apply (coneSquare k T f).hom_ext
  · rw [Category.assoc, endpointInverse_fst, endpointZero, toFiber_fst]
    apply NatTrans.ext
    funext j x
    exact (map_zero ((restrict k T (mappingCone.inr f)).app j).hom).symm
  · erw [Category.assoc, endpointInverse_snd, ← Category.assoc, endpointZero,
      toFiber_snd, inverse_base]
    apply NatTrans.ext
    funext j x
    exact (map_zero ((witness k T f).app j).hom).symm

/-- First composite homotopic to the identity over Map(G,T). -/
def endpointLeftHomotopy :
    OverHomotopy (underlyingMap (restrict k T (mappingCone.inr f)))
      (endpointComparison k T f ≫ endpointInverse k T f) :=
  (leftHomotopy (linearHomComplex k F T)).baseChange (coneSquare k T f) _ (by
    rw [Category.assoc, endpointInverse_fst, endpointComparison_fst]) (by
    rw [Category.assoc, endpointInverse_snd, ← Category.assoc, endpointComparison_snd,
      Category.assoc]
    rfl)

/-- Second composite homotopic to the identity over the same base. -/
def endpointRightHomotopy :
    OverHomotopy (pullback.fst (underlyingMap (restrict k T f)) (last (mappingModule k F T)))
      (endpointInverse k T f ≫ endpointComparison k T f) := by
    have h₁ : (endpointInverse k T f ≫ endpointComparison k T f) ≫ pullback.fst _ _ =
        pullback.fst _ _ := by
      rw [Category.assoc, endpointComparison_fst, endpointInverse_fst]
    have h₂ : (endpointInverse k T f ≫ endpointComparison k T f) ≫ pullback.snd _ _ =
        pullback.snd _ _ ≫ inverse (linearHomComplex k F T) ≫
          EndpointPath.compare _ _ (pathProjection k T F) := by
      rw [Category.assoc, endpointComparison_snd, ← Category.assoc, endpointInverse_snd,
        Category.assoc]
    exact (rightHomotopy (linearHomComplex k F T)).baseChange
      (IsPullback.of_hasPullback (underlyingMap (restrict k T f)) (last (mappingModule k F T))) _
      h₁ h₂

end GLCFoundations.MappingFiber
