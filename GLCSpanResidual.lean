import GLCSpanMask
import GLCSpanUnderVertex

/-! # Lifting the two residual paths of a cone square -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.ConeTrack
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule MappingFiber PathExtension EndpointPath
open scoped ZeroObject

namespace Lift
variable {k : Type u} [Field k] (B : CochainComplex (ModuleCat.{u} k) ℤ)
  {S J : SSet.{u}} {t : SimplexCategoryᵒᵖ}

def lift (H : S ⊗ I ⟶ underlying (target B)) (e : endpoint S 0 ≫ H = zeroOn _ _) :=
  pack _ H e ≫ inverse B

theorem project (H : S ⊗ I ⟶ underlying (target B)) (e : endpoint S 0 ≫ H = zeroOn _ _) :
    lift B H e ≫ underlyingMap (EndpointPath.projection B) = endpoint S 1 ≫ H := by
  rw [lift,Category.assoc,inverse_projection,pack_last]

theorem natural (H : S ⊗ I ⟶ underlying (target B)) (e : endpoint S 0 ≫ H = zeroOn _ _)
    (p : J ⟶ S) (e' : endpoint J 0 ≫ (p ▷ I) ≫ H = zeroOn _ _) :
    p ≫ lift B H e = lift B ((p ▷ I) ≫ H) e' := by
  rw [lift,lift,← Category.assoc]
  congr 1
  apply based_ext
  rw [Category.assoc,pack_incl,pack_incl,run_pre,run_transpose,run_transpose]

theorem zero (H : S ⊗ I ⟶ underlying (target B)) (e : endpoint S 0 ≫ H = zeroOn _ _)
    (p : J ⟶ S) (h : (p ▷ I) ≫ H = zeroOn _ _) :
    p ≫ lift B H e = zeroOn (PathExtension.paths B) J := by
  rw [lift,← Category.assoc,← inverse_base]
  congr 1
  apply based_ext
  rw [Category.assoc,pack_incl,run_pre,run_transpose,run_base,h]

private def high (a b : I.{u}.obj t) : I.{u}.obj t :=
  SSet.stdSimplex.objMk ⟨fun i => max (a.down.toOrderHom i) (b.down.toOrderHom i),
    fun _ _ h => max_le_max (a.down.toOrderHom.monotone h) (b.down.toOrderHom.monotone h)⟩

private theorem high_zero (a : I.{u}.obj t) : high a (clock t 0) = a := by
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change (max (a.down.toOrderHom i) (0 : Fin 2)) = _
  rw [max_eq_left (by simp)]
private theorem high_one (a : I.{u}.obj t) : high a (clock t 1) = clock t 1 := by
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change (max (a.down.toOrderHom i) (1 : Fin 2)) = _
  exact max_eq_right (Fin.le_last (n := 1) _)
private theorem high_swap (a b : I.{u}.obj t) : high a b = high b a := by
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact (max_comm (a.down.toOrderHom i) (b.down.toOrderHom i))


variable (R : S ⊗ I ⟶ underlying (target B))

def slide : (S ⊗ I) ⊗ I ⟶ S ⊗ I where
  app _ x := (x.1.1,high x.1.2 x.2)
  naturality _ _ _ := rfl

def extraH := diff (target B) (hold _ ≫ R) (slide ≫ R)

theorem extra_start : endpoint _ 0 ≫ extraH B R = zeroOn _ _ := by
  apply NatTrans.ext
  funext t x
  change (show (target B).obj t from R.app t x) - (show (target B).obj t from R.app t (x.1,high x.2 (clock t 0))) = 0
  rw [high_zero,Prod.mk.eta,sub_self]

def extra := lift B (extraH B R) (extra_start B R)

theorem extra_project (e : endpoint S 1 ≫ R = zeroOn _ _) :
    extra B R ≫ underlyingMap (EndpointPath.projection B) = R := by
  rw [extra,project]
  apply NatTrans.ext
  funext t x
  have h : R.app t (x.1,clock t 1) = (0 : (target B).obj t) := congrFun (NatTrans.congr_app e t) x.1
  change (show (target B).obj t from R.app t x) - (show (target B).obj t from R.app t (x.1,high x.2 (clock t 1))) = _
  rw [high_one,h,sub_zero]

theorem extra_end :
    endpoint S 1 ≫ extra B R = zeroOn (PathExtension.paths B) S := by
  apply zero
  apply NatTrans.ext
  funext t x
  change (show (target B).obj t from R.app t (x.1,clock t 1)) - (show (target B).obj t from R.app t (x.1,high (clock t 1) x.2)) = 0
  rw [high_swap,high_one,sub_self]

theorem extra_natural (p : J ⟶ S) :
    (p ▷ I) ≫ extra B R = extra B ((p ▷ I) ≫ R) :=
  natural B _ (extra_start B R) _ (extra_start B ((p ▷ I) ≫ R))

theorem extra_zero (p : J ⟶ S) (e : (p ▷ I) ≫ R = zeroOn _ _) :
    (p ▷ I) ≫ extra B R = zeroOn (PathExtension.paths B) _ := by
  rw [extra_natural,e]
  rw [← Category.id_comp (extra _ _)]
  apply zero
  change extraH _ _ = _
  exact diff_self _ (zeroOn _ _)

end Lift
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G : CochainComplex A ℤ} (f : F ⟶ G)
  [HasHomotopyCofiber f]
abbrev observe : endpointFiber k T f ⊗ I ⟶ underlying (mappingModule k F T) :=
  run (pullback.snd _ _ ≫ incl (mappingModule k F T))

omit [HasHomotopyCofiber f] in
theorem observe_zero : endpoint _ 0 ≫ observe k T f = zeroOn _ _ := by
  rw [observe,run_eval,Category.assoc,EndpointPath.first]
  rfl

omit [HasHomotopyCofiber f] in
theorem observe_end : endpoint _ 1 ≫ observe k T f =
    pullback.fst _ _ ≫ underlyingMap (restrict k T f) := by
  rw [observe,run_eval,Category.assoc,pullback.condition]

theorem observe_whisker : (coconeMap k T f ▷ I) ≫ observe k T f = whisker k T f := by
  rw [observe,← run_pre,← Category.assoc,coconeMap_run]

abbrev retract := endpointInverse k T f ≫ coconeMap k T f

def swapTimes (S : SSet.{u}) : (S ⊗ I) ⊗ I ⟶ (S ⊗ I) ⊗ I where
  app _ a := ((a.1.1,a.2),a.1.2)
  naturality _ _ _ := rfl

def vary := swapTimes _ ≫ ((reverseCylinder k T f).hom ▷ I) ≫ observe k T f

def errorPath := diff (mappingModule k F T) (vary k T f)
  (((retract k T f ▷ I) ▷ I) ≫ vary k T f)

theorem retract_twice : retract k T f ≫ retract k T f = retract k T f := by
  rw [retract,Category.assoc,← Category.assoc (coconeMap _ _ _),coconeMap_inverse,Category.id_comp]

theorem error_start : endpoint _ 0 ≫ errorPath k T f = zeroOn _ _ := by
  have h : endpoint _ 0 ≫ vary k T f = (retract k T f ▷ I) ≫ observe k T f := by
    rw [← (show endpoint _ 0 ≫ (reverseCylinder k T f).hom = retract k T f from
      (reverseCylinder k T f).start)]
    rfl
  rw [errorPath,pre_diff,h,← Category.assoc,
    show endpoint _ 0 ≫ ((retract k T f ▷ I) ▷ I) = (retract k T f ▷ I) ≫ endpoint _ 0 from rfl,
    Category.assoc,h,← Category.assoc,← comp_whiskerRight,retract_twice,diff_self]

def residual := Lift.lift (linearHomComplex k F T) (errorPath k T f) (error_start k T f)


theorem residual_project : residual k T f ≫ underlyingMap (EndpointPath.projection (linearHomComplex k F T)) =
    diff (mappingModule k F T) (observe k T f) ((endpointInverse k T f ▷ I) ≫ whisker k T f) := by
  have h : endpoint _ 1 ≫ vary k T f = observe k T f := by
    change ((endpoint _ 1 ≫ (reverseCylinder k T f).hom) ▷ I) ≫ observe k T f = _
    rw [(reverseCylinder k T f).finish,id_whiskerRight,Category.id_comp]
  rw [residual,Lift.project,errorPath,pre_diff,h,← Category.assoc,
    show endpoint _ 1 ≫ ((retract k T f ▷ I) ▷ I) = (retract k T f ▷ I) ≫ endpoint _ 1 from rfl,
    Category.assoc,h,retract,comp_whiskerRight,Category.assoc,observe_whisker]

theorem residual_image : (coconeMap k T f ▷ I) ≫ residual k T f =
    zeroOn (PathExtension.paths (linearHomComplex k F T)) _ := by
  apply Lift.zero
  rw [errorPath,pre_diff,← Category.assoc,← comp_whiskerRight,← comp_whiskerRight,
    retract,← Category.assoc,coconeMap_inverse,Category.id_comp,diff_self]
  rfl

set_option maxHeartbeats 800000 in
theorem residual_edge (i : Fin 2) : endpoint _ i ≫ residual k T f =
    zeroOn (PathExtension.paths (linearHomComplex k F T)) _ := by
  apply Lift.zero
  have h : (endpoint _ i ▷ I) ≫ vary k T f =
      (reverseCylinder k T f).hom ≫ endpoint _ i ≫ observe k T f := rfl
  rw [errorPath,pre_diff,← Category.assoc,← comp_whiskerRight,
    show endpoint _ i ≫ (retract k T f ▷ I) = retract k T f ≫ endpoint _ i from rfl,
    comp_whiskerRight,Category.assoc,h]
  by_cases hi : i = 0
  · subst i
    rw [observe_zero]
    exact diff_self _ (zeroOn _ _)
  have hi1 : i = 1 := by omega
  subst i
  have e : (reverseCylinder k T f).hom ≫ endpoint _ 1 ≫ observe k T f =
      hold _ ≫ pullback.fst _ _ ≫ underlyingMap (restrict k T f) := by
    rw [observe_end,← Category.assoc,(reverseCylinder k T f).over,Category.assoc]
  rw [e,← Category.assoc (retract k T f ▷ I),
    show (retract k T f ▷ I) ≫ hold _ = hold _ ≫ retract k T f from rfl,
    Category.assoc _ (retract k T f),← Category.assoc (retract k T f),retract,
    Category.assoc (endpointInverse k T f),coconeMap_fst,endpointInverse_fst,diff_self]
  rfl

end GLCFoundations.ConeTrack
