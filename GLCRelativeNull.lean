import GLCRelativeLoopColimit
import GLCRelativeStageFaces
import GLCRightExactCycles

/-! Prescribed based nullhomotopies in all positive dimensions.
Unlike the loop class result, this lifts a particular simplex, so
bounded finite terms are required of the probe itself. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.RightLoop
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve ConeTrack Moore
variable {k : Type u} [Field k] {A X Y : Ch k}

open RightExact SimplicialModule
variable {n : ℕ}

abbrev zeroCell (A X : Ch k) (n : ℕ) := put n (0 : (M A X) _⦋n⦌)

theorem zero_post (A : Ch k) (b : X ⟶ Y) (n : ℕ) :
    ((rights A).map b).app (op ⦋n⦌) (zeroCell A X n) = zeroCell A Y n := by
  letI := mappingSimplicialCategory (A:=ModuleCat.{u} k) k
  have h := Right.toRight_natural (X:=A) (Y:=X) (X':=A) (Y':=Y)
    (underlyingMap (FiberCone.push k A b))
  have e : put n (((FiberCone.push k A b).app (op ⦋n⦌)).hom 0) =
      ((rights A).map b).app (op ⦋n⦌) (zeroCell A X n) :=
    congrFun (NatTrans.congr_app h (op ⦋n⦌)) (ULift.up (0 : (M A X) _⦋n⦌))
  rw [map_zero] at e
  exact e.symm

def Sphere (x : (R A X) _⦋n+1⦌) :=
  ∀ i : Fin (n+2), (R A X).δ i x = zeroCell A X n

def Null (x : (R A X) _⦋n+1⦌) (t : (R A X) _⦋n+2⦌) :=
  ∀ r : Fin (n+3), (R A X).δ r t = if r = 0 then x else zeroCell A X (n+1)

theorem sphere_post (b : X ⟶ Y) {x : (R A X) _⦋n+1⦌} (s : Sphere x) :
    Sphere (A:=A) (X:=Y) (n:=n) (((rights A).map b).app _ x) := by
  intro i
  refine (congrFun (((rights A).map b).naturality (SimplexCategory.δ i).op) x).symm.trans ?_
  exact (congrArg (((rights A).map b).app _) (s i)).trans (zero_post A b n)

theorem null_post (b : X ⟶ Y) {x : (R A X) _⦋n+1⦌} {t : (R A X) _⦋n+2⦌} (w : Null x t) :
    Null (A:=A) (X:=Y) (n:=n) (((rights A).map b).app _ x) (((rights A).map b).app _ t) := by
  intro i
  refine (congrFun (((rights A).map b).naturality (SimplexCategory.δ i).op) t).symm.trans
    ((congrArg (((rights A).map b).app _) (w i)).trans ?_)
  split
  · rfl
  exact zero_post A b (n+1)

variable {J : Type u} [SmallCategory J] [IsFiltered J] {i : J} {D : J ⥤ Ch k} {q : Cocone D}

theorem prescribed (h : IsColimit q) (a : BoundedFiniteFieldGrading A.X)
    (x : (R A (D.obj i)) _⦋n+1⦌) (s : Sphere x) (t : (R A q.pt) _⦋n+2⦌)
    (w : Null (((rights A).map (q.ι.app i)).app _ x) t) :
    ∃ j, ∃ p : i ⟶ j, ∃ u : (R A (D.obj j)) _⦋n+2⦌,
      ((rights A).map (q.ι.app j)).app _ u = t ∧
      Sphere (A:=A) (X:=D.obj j) (n:=n) (((rights A).map (D.map p)).app _ x) ∧
      Null (((rights A).map (D.map p)).app _ x) u := by
  let b (r : Fin (n+3)) := if r = 0 then x else zeroCell A (D.obj i) (n+1)
  have e (r : Fin (n+3)) :
      (R A q.pt).δ r t = ((rights A).map (q.ι.app i)).app _ (b r) := by
    refine (w r).trans ?_
    unfold b
    split
    · rfl
    exact (zero_post A _ _).symm
  obtain ⟨j,p,u,d,c⟩ := RelativeStage.liftFaces (strictRight h a) (n:=n+1) (i:=i) b t e
  refine ⟨j,p,u,d,sphere_post (D.map p) s,fun r => (c r).trans ?_⟩
  unfold b
  split
  · rfl
  exact zero_post A _ _

theorem eventual_null (h : IsColimit q) (a : BoundedFiniteFieldGrading A.X)
    (x : (R A (D.obj i)) _⦋n+1⦌) (s : Sphere x) :
    (∃ t : (R A q.pt) _⦋n+2⦌, Null (((rights A).map (q.ι.app i)).app _ x) t) ↔
    ∃ j, ∃ p : i ⟶ j, ∃ u : (R A (D.obj j)) _⦋n+2⦌,
      Null (((rights A).map (D.map p)).app _ x) u := by
  constructor
  · rintro ⟨t,w⟩
    obtain ⟨j,p,u,_,_,r⟩ := prescribed h a x s t w
    exact ⟨j,p,u,r⟩
  rintro ⟨j,p,u,r⟩
  have e := null_post (q.ι.app j) r
  refine ⟨((rights A).map (q.ι.app j)).app _ u,?_⟩
  have z : ((rights A).map (q.ι.app j)).app _ (((rights A).map (D.map p)).app _ x) =
      ((rights A).map (q.ι.app i)).app _ x :=
    congrFun (NatTrans.congr_app (((rights A).map_comp _ _).symm.trans
      (congrArg (rights A).map (q.w p))) _) x
  rw [z] at e
  exact e

end GLCFoundations.FilteredField.RightLoop
