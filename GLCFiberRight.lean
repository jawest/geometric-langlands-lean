import GLCFiberEndpoint

/-! # The fixed-source comparison on right mapping spaces of the coherent nerve -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.FiberCone
open CoherentNerve.Right SimplicialModule PathExtension EndpointPath
open ConeTrack (rightMaps rightIso)

variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] (K : CochainComplex A ℤ)
  {F G : CochainComplex A ℤ} (f : F ⟶ G) [HasHomotopyCofiber f]

/-- This induces postcomposition on every mixed interval. -/
def rightPush (a : F ⟶ G) : rightMaps k F K ⟶ rightMaps k G K :=
  (rightIso k F K).hom ≫ model.{u,max u v}.map (underlyingMap (push k K a)) ≫ (rightIso k G K).inv

abbrev rightFiber (a : F ⟶ G) := model.{u,max u v}.obj (endpointFiber k K a)

private abbrev fst (a : F ⟶ G) := pullback.fst (underlyingMap (push k K a))
  (last (mappingModule k K G))
private abbrev snd (a : F ⟶ G) := pullback.snd (underlyingMap (push k K a))
  (last (mappingModule k K G))

def rightBase (a : F ⟶ G) : rightFiber k K a ⟶ rightMaps k F K :=
  model.{u,max u v}.map (fst k K a) ≫ (rightIso k F K).inv

theorem right_pullback (a : F ⟶ G) :
    IsPullback (rightBase k K a) (model.{u,max u v}.map (snd k K a)) (rightPush k K a)
      (model.{u,max u v}.map (last (mappingModule k K G)) ≫ (rightIso k G K).inv) := by
  have sq := model_pullback.{u,max u v} (IsPullback.of_hasPullback (underlyingMap (push k K a))
    (last (mappingModule k K G)))
  refine sq.of_iso (Iso.refl _) (rightIso k F K).symm (Iso.refl _) (rightIso k G K).symm
    ?_ ?_ ?_ ?_
  · simp [rightBase, fst]
  · simp [snd]
  · simp [rightPush]
  · simp

def rightCone : rightMaps k (obj f) K ⟶ rightFiber k K f :=
  (rightIso k (obj f) K).hom ≫ model.{u,max u v}.map (coneMap k K f)

def rightInverse : rightFiber k K f ⟶ rightMaps k (obj f) K :=
  model.{u,max u v}.map (endpointInverse k K f) ≫ (rightIso k (obj f) K).inv

theorem right_retraction : rightCone k K f ≫ rightInverse k K f = 𝟙 _ := by
  rw [rightCone, rightInverse, Category.assoc, ← Category.assoc (model.{u,max u v}.map _),
    ← CategoryTheory.Functor.map_comp, coneMap_inverse, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.hom_inv_id]

theorem right_base : rightCone k K f ≫ rightBase k K f =
    rightPush k K (π f) := by
  rw [rightCone, rightBase, Category.assoc, ← Category.assoc (model.{u,max u v}.map _),
    ← CategoryTheory.Functor.map_comp, fst, coneMap_fst]
  rfl

theorem rightPush_whisker (a : F ⟶ G) :
    letI := mappingSimplicialCategory (A := A) k
    rightPush k K a = CoherentNerve.Right.whisker (𝟙 K) a := by
  letI := mappingSimplicialCategory (A := A) k
  rw [CoherentNerve.Right.whisker, op_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
  erw [Category.id_comp]
  rw [rightPush, ← postcomposition]
  rfl

/-- The reverse composite contracts to the identity through maps over the
right mapping space into F. Together with right_retraction this gives an
explicit simplicial homotopy equivalence over the base. -/
def rightReverse : OverHomotopy (rightBase k K f) (rightInverse k K f ≫ rightCone k K f) where
  hom := time _ ≫ model.{u,max u v}.map (reverseCylinder k K f).hom
  start := by
    rw [← Category.assoc, time_endpoint, ← CategoryTheory.Functor.map_comp,
      (reverseCylinder k K f).start, CategoryTheory.Functor.map_comp, rightInverse,
      rightCone, Category.assoc, Iso.inv_hom_id_assoc]
  finish := by
    rw [← Category.assoc, time_endpoint, ← CategoryTheory.Functor.map_comp,
      (reverseCylinder k K f).finish, CategoryTheory.Functor.map_id]
  over := by
    rw [rightBase, Category.assoc, ← Category.assoc (model.{u,max u v}.map _),
      ← CategoryTheory.Functor.map_comp, (reverseCylinder k K f).over,
      CategoryTheory.Functor.map_comp, Category.assoc (model.{u,max u v}.map _),
      ← Category.assoc (time _), time_hold]

theorem rightInverse_over : rightInverse k K f ≫ rightPush k K (π f) =
    rightBase k K f := by
  rw [rightInverse, rightPush, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, ← CategoryTheory.Functor.map_comp, endpointInverse_fst]
  rfl

end GLCFoundations.FiberCone
