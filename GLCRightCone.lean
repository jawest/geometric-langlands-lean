import GLCRightPullback
import GLCConeRelative

/-! # The cone comparison in the flag model of right mapping spaces

The interval coordinate on a mixed flag is given by the last-vertex
comparison. This transports the relative cylinder and the strict retraction
to the right mapping space. The target is a pullback against the flag
model of the enriched based paths.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.CoherentNerve.Right
open PathExtension EndpointPath

variable {K L : SSet.{u}}

private def pair {n : ℕ} (x : Family K n) (y : Family L n) : Family (K ⊗ L) n where
  maps i := {
    app t a := ((x.maps i).app t a, (y.maps i).app t a)
    naturality := by
      intro r s θ
      funext a
      exact Prod.ext (congrFun ((x.maps i).naturality θ) a)
        (congrFun ((y.maps i).naturality θ) a) }
  prepend i j t a b := Prod.ext (x.prepend i j t a b) (y.prepend i j t a b)

/-- Parametrize a family of path cubes by a simplex of the interval. -/
def time (K : SSet.{u}) : model.{u,v}.obj K ⊗ I ⟶ model.{u,v}.obj (K ⊗ I) where
  app t x := ULift.up (pair x.1.down ((embed I).app t (ULift.up x.2.down)))
  naturality := by
    intro r s θ
    funext x
    have e := congrFun ((embed I.{u}).naturality θ) (ULift.up x.2.down)
    exact congrArg (fun a => ULift.up (pair ((flags K).map θ x.1.down) a)) e

theorem time_endpoint (K : SSet.{u}) (i : Fin 2) :
    endpoint _ i ≫ time.{u,v} K = model.map (endpoint K i) := by
  apply NatTrans.ext
  funext t x
  apply ULift.ext
  apply Family.ext
  funext j
  apply NatTrans.ext
  funext s a
  rfl

theorem time_hold (K : SSet.{u}) : time.{u,v} K ≫ model.map (hold K) = hold _ := rfl

end GLCFoundations.CoherentNerve.Right

namespace GLCFoundations.ConeTrack
open CoherentNerve.Right SimplicialModule MappingFiber PathExtension EndpointPath

variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] (T : CochainComplex A ℤ)
  {F G : CochainComplex A ℤ} (f : F ⟶ G) [HasHomotopyCofiber f]


def rightMaps (F : CochainComplex A ℤ) : SSet.{max u v} :=
  letI := mappingSimplicialCategory (A := A) k
  hom F T

def rightIso (F : CochainComplex A ℤ) :
    rightMaps k T F ≅ model.{u,max u v}.obj (underlying (mappingModule k F T)) :=
  letI := mappingSimplicialCategory (A := A) k
  flagsIso F T

/-- This induces precomposition on every mixed interval. -/
def rightRestrict (a : F ⟶ G) : rightMaps k T G ⟶ rightMaps k T F :=
  (rightIso k T G).hom ≫ model.{u,max u v}.map (underlyingMap (restrict k T a)) ≫ (rightIso k T F).inv

abbrev rightFiber (a : F ⟶ G) := model.{u,max u v}.obj (endpointFiber k T a)

private abbrev fst (a : F ⟶ G) := pullback.fst (underlyingMap (restrict k T a))
  (last (mappingModule k F T))
private abbrev snd (a : F ⟶ G) := pullback.snd (underlyingMap (restrict k T a))
  (last (mappingModule k F T))

def rightBase (a : F ⟶ G) : rightFiber k T a ⟶ rightMaps k T G :=
  model.{u,max u v}.map (fst k T a) ≫ (rightIso k T G).inv

theorem right_pullback (a : F ⟶ G) :
    IsPullback (rightBase k T a) (model.{u,max u v}.map (snd k T a)) (rightRestrict k T a)
      (model.{u,max u v}.map (last (mappingModule k F T)) ≫ (rightIso k T F).inv) := by
  have sq := model_pullback.{u,max u v} (IsPullback.of_hasPullback (underlyingMap (restrict k T a))
    (last (mappingModule k F T)))
  refine sq.of_iso (Iso.refl _) (rightIso k T G).symm (Iso.refl _) (rightIso k T F).symm
    ?_ ?_ ?_ ?_
  · simp [rightBase, fst]
  · simp [snd]
  · simp [rightRestrict]
  · simp

def rightCocone : rightMaps k T (mappingCone f) ⟶ rightFiber k T f :=
  (rightIso k T (mappingCone f)).hom ≫ model.{u,max u v}.map (coconeMap k T f)

def rightInverse : rightFiber k T f ⟶ rightMaps k T (mappingCone f) :=
  model.{u,max u v}.map (endpointInverse k T f) ≫ (rightIso k T (mappingCone f)).inv

theorem right_retraction : rightCocone k T f ≫ rightInverse k T f = 𝟙 _ := by
  rw [rightCocone, rightInverse, Category.assoc, ← Category.assoc (model.{u,max u v}.map _),
    ← CategoryTheory.Functor.map_comp, coconeMap_inverse, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.hom_inv_id]

theorem right_base : rightCocone k T f ≫ rightBase k T f =
    rightRestrict k T (mappingCone.inr f) := by
  rw [rightCocone, rightBase, Category.assoc, ← Category.assoc (model.{u,max u v}.map _),
    ← CategoryTheory.Functor.map_comp, fst, coconeMap_fst]
  rfl

def rightRelative : rightMaps k T (mappingCone f) ⊗ I ⟶ rightFiber k T f :=
  ((rightIso k T (mappingCone f)).hom ▷ I) ≫ time _ ≫ model.{u,max u v}.map (relative k T f)

theorem rightRelative_start : endpoint _ 0 ≫ rightRelative k T f =
    (rightIso k T (mappingCone f)).hom ≫ model.{u,max u v}.map (endpointComparison k T f) := by
  rw [rightRelative, ← Category.assoc, show endpoint _ 0 ≫ ((rightIso k T (mappingCone f)).hom ▷ I) =
    (rightIso k T (mappingCone f)).hom ≫ endpoint _ 0 from rfl, Category.assoc, ← Category.assoc (endpoint _ _),
    time_endpoint, ← CategoryTheory.Functor.map_comp, relative_start]

theorem rightRelative_finish : endpoint _ 1 ≫ rightRelative k T f = rightCocone k T f := by
  rw [rightRelative, ← Category.assoc, show endpoint _ 1 ≫ ((rightIso k T (mappingCone f)).hom ▷ I) =
    (rightIso k T (mappingCone f)).hom ≫ endpoint _ 1 from rfl, Category.assoc, ← Category.assoc (endpoint _ _),
    time_endpoint, ← CategoryTheory.Functor.map_comp, relative_finish, rightCocone]

theorem rightRelative_over :
    rightRelative k T f ≫ rightBase k T f = hold _ ≫ rightRestrict k T (mappingCone.inr f) := by
  rw [rightRelative, rightBase, Category.assoc, Category.assoc, ← Category.assoc (model.{u,max u v}.map _),
    ← CategoryTheory.Functor.map_comp, fst, relative_over, CategoryTheory.Functor.map_comp,
    Category.assoc (model.{u,max u v}.map _), ← Category.assoc (time _), time_hold]
  rfl

theorem rightRestrict_whisker (a : F ⟶ G) :
    letI := mappingSimplicialCategory (A := A) k
    rightRestrict k T a = CoherentNerve.Right.whisker a (𝟙 T) := by
  letI := mappingSimplicialCategory (A := A) k
  rw [CoherentNerve.Right.whisker, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [rightRestrict, ← precomposition]
  rfl

/-- Both cylinders start at the same map. Subtracting the difference of
their paths keeps the base fixed and goes from the reverse composite to
the identity without choosing a concatenation. -/
def reverseCylinder : OverHomotopy (fst k T f) (endpointInverse k T f ≫ coconeMap k T f) := by
  let P := endpointFiber k T f
  let p := fst k T f
  let q := snd k T f
  let g := endpointInverse k T f
  let a := coconeMap k T f
  let h := (g ▷ I) ≫ relative k T f
  let e := endpointRightHomotopy k T f
  have ga : (g ≫ a) ≫ p = p := by
    rw [Category.assoc, coconeMap_fst, endpointInverse_fst]
  have ho : h ≫ p = hold P ≫ p := by
    rw [Category.assoc, relative_over, ← Category.assoc,
      show (g ▷ I) ≫ hold _ = hold P ≫ g from rfl, Category.assoc, endpointInverse_fst]
  have hs : endpoint P 0 ≫ h = endpoint P 0 ≫ e.hom := by
    rw [← Category.assoc, show endpoint P 0 ≫ (g ▷ I) = g ≫ endpoint _ 0 from rfl,
      Category.assoc, relative_start, e.start]
  have ht : endpoint P 1 ≫ h = g ≫ a := by
    rw [← Category.assoc, show endpoint P 1 ≫ (g ▷ I) = g ≫ endpoint _ 1 from rfl,
      Category.assoc, relative_finish]
  let r := subtract (hold P ≫ (g ≫ a) ≫ q) (subtract (h ≫ q) (e.hom ≫ q))
  have eq : (hold P ≫ p) ≫ underlyingMap (restrict k T f) = r ≫ last (mappingModule k F T) := by
    have w : q ≫ last (mappingModule k F T) = p ≫ underlyingMap (restrict k T f) :=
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

/-- The reverse composite contracts to the identity through maps over the
right mapping space from G. Together with right_retraction this gives an
explicit simplicial homotopy equivalence over the base. -/
def rightReverse : OverHomotopy (rightBase k T f) (rightInverse k T f ≫ rightCocone k T f) where
  hom := time _ ≫ model.{u,max u v}.map (reverseCylinder k T f).hom
  start := by
    rw [← Category.assoc, time_endpoint, ← CategoryTheory.Functor.map_comp,
      (reverseCylinder k T f).start, CategoryTheory.Functor.map_comp, rightInverse,
      rightCocone, Category.assoc, Iso.inv_hom_id_assoc]
  finish := by
    rw [← Category.assoc, time_endpoint, ← CategoryTheory.Functor.map_comp,
      (reverseCylinder k T f).finish, CategoryTheory.Functor.map_id]
  over := by
    rw [rightBase, Category.assoc, ← Category.assoc (model.{u,max u v}.map _),
      ← CategoryTheory.Functor.map_comp, (reverseCylinder k T f).over,
      CategoryTheory.Functor.map_comp, Category.assoc (model.{u,max u v}.map _),
      ← Category.assoc (time _), time_hold]

theorem rightInverse_over : rightInverse k T f ≫ rightRestrict k T (mappingCone.inr f) =
    rightBase k T f := by
  rw [rightInverse, rightRestrict, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, ← CategoryTheory.Functor.map_comp, endpointInverse_fst]
  rfl

end GLCFoundations.ConeTrack
