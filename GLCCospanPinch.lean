import GLCCospanFull
import GLCCospanIncoming

/-!
# Incoming maps give paths based at the actual fixed-source cone

On the subdivision, the empty subset recovers d. At the other end
the full flag is the precomposition of the signed square. Both endpoints
are in the original cospan orientation.
-/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FiberCone.Cospan.Terminal
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule PathExtension EndpointPath
open ConeTrack (rightMaps rightIso)
open scoped ZeroObject
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G : CochainComplex A ℤ} (f : F ⟶ G)
  [HasZeroObject (CochainComplex A ℤ)]
variable [HasHomotopyCofiber f] (d : (Cospan.fixed k T f 0) _⦋0⦌) {n m : ℕ}

abbrev fiberAt := pathFiber (squareMap k T f) d

variable (x : (mapsIn k T f d) _⦋n⦌)

def pinch : Grid.{u,max u v} n ⊗ I ⟶ Cospan.fixed k T f 0 :=
  coneMovie k T f (reflectedInput k T f d) ((leftIso k T f d).hom.app _ x) ≫
    (reflect k T f 0).inv

theorem pinch_start : endpoint _ 0 ≫ pinch k T f d x = Under.fixed d _ := by
  rw [pinch,← Category.assoc,coneMovie_start]
  apply NatTrans.ext
  funext t a
  let p := reflect k T f 0
  change p.inv.app t ((dualFiber k T f 0).map (collapse t.unop.len).op
    (p.hom.app (op ⦋0⦌) d)) = _
  refine (congrFun (p.inv.naturality (collapse t.unop.len).op) _).trans ?_
  exact congrArg ((Cospan.fixed k T f 0).map (collapse t.unop.len).op)
    (congrFun (NatTrans.congr_app p.hom_inv_id _) d)

theorem pinch_end : endpoint _ 1 ≫ pinch k T f d x =
    ((readProjection k T f).app (op ⦋n⦌) ((projection k T f d).app _ x)) ≫ squareMap k T f := by
  rw [pinch,← Category.assoc,coneMovie_end,Category.assoc]
  rfl

theorem pinch_natural (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    pinch k T f d ((mapsIn k T f d).map θ.op x) = (gridMap θ ▷ I) ≫ pinch k T f d x := by
  have e := congrFun ((leftIso k T f d).hom.naturality θ.op) x
  change (leftIso k T f d).hom.app _ ((mapsIn k T f d).map θ.op x) =
    (coneMorphisms k T f (reflectedInput k T f d)).map θ.op ((leftIso k T f d).hom.app _ x) at e
  rw [pinch,e,coneMovie_natural,Category.assoc]
  rfl

def test : Grid.{u,max u v} n ⟶ fiberAt k T f d :=
  pairPath _ d _ (pinch k T f d x) (pinch_start k T f d x) (pinch_end k T f d x)

theorem test_base : test k T f d x ≫ baseMap _ _ =
    (readProjection k T f).app (op ⦋n⦌) ((projection k T f d).app _ x) :=
  pairPath_base _ _ _ _ _ _

theorem test_path : run (test k T f d x ≫ pathMap _ _) = pinch k T f d x :=
  pairPath_run _ _ _ _ _ _

theorem test_natural (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    test k T f d ((mapsIn k T f d).map θ.op x) = gridMap θ ≫ test k T f d x := by
  apply path_ext
  · rw [test_base,Category.assoc,test_base]
    exact congrFun ((projection k T f d ≫ readProjection k T f).naturality θ.op) x
  rw [test_path,Category.assoc,run_pre,test_path,pinch_natural]

def incomingComparison : mapsIn k T f d ⟶ Ex.{u,max u v} (fiberAt k T f d) where
  app t y := test (n := t.unop.len) k T f d y
  naturality r s θ := by
    funext y
    exact test_natural (n := r.unop.len) (m := s.unop.len) k T f d y (arr θ.unop)

theorem incomingComparison_base :
    incomingComparison k T f d ≫ exMap (baseMap _ _) = projection k T f d ≫ readProjection k T f := by
  apply NatTrans.ext
  funext t y
  exact test_base (n := t.unop.len) k T f d y

end GLCFoundations.FiberCone.Cospan.Terminal
