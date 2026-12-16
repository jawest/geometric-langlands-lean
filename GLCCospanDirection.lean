import GLCCospanAction
import GLCSpanUnderComparison
import GLCSpanEncoding

/-!
# Incoming maps to the signed square in reflected coordinates

The initial block in the reflected nerve is constant at the signed square.
The other endpoint is the prescribed cone. The empty flag selects that
cone, while the full flag evaluates the varying map into the shifted cone.
-/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FiberCone.Cospan.Terminal
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule PathExtension EndpointPath
open ConeTrack (rightMaps rightIso sumFilm swapTimes)
open ConeTrack.Lift
open scoped ZeroObject
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G : CochainComplex A ℤ} (f : F ⟶ G)
  [HasHomotopyCofiber f] [HasZeroObject (CochainComplex A ℤ)]
  (d : (dualFiber k T f 0) _⦋0⦌) {n m : ℕ}

def coneMorphisms : SSet.{max u v} :=
  letI := mappingSimplicialCategory (A := A) k
  Under.maps (reflected k f) d

/-- Reverse the two endpoint objects but keep the same path flags. -/
def changeDirection :
    letI := mappingSimplicialCategory (A := A) k
    Right.hom (op (obj f)) (op T) ≅ rightMaps k (obj f) T :=
  letI := mappingSimplicialCategory (A := A) k
  flagsIso (op (obj f)) (op T) ≪≫ (rightIso k (obj f) T).symm

def coneProjection : coneMorphisms k T f d ⟶ rightMaps k (obj f) T :=
  letI := mappingSimplicialCategory (A := A) k
  Under.project (reflected k f) d ≫ (changeDirection k T f).hom

def readProjection : rightMaps k (obj f) T ⟶ Ex.{u,max u v} (rightMaps k (obj f) T) :=
  letI := mappingSimplicialCategory (A := A) k
  Under.evaluate T (obj f)

abbrev dualPathFiber := pathFiber (dualMap k T f) d

variable (x : (coneMorphisms k T f d) _⦋n⦌)

theorem projection_read :
    letI := mappingSimplicialCategory (A := A) k
    inFlag k T f ((coneProjection k T f d).app (op ⦋n⦌) x) = Right.read (Under.arrow x) := by
  letI := mappingSimplicialCategory (A := A) k
  have e : coneProjection k T f d ≫ (rightIso k (obj f) T).hom =
      Under.project (reflected k f) d ≫ (flagsIso (op (obj f)) (op T)).hom := by
    rw [coneProjection,changeDirection,Iso.trans_hom,Iso.symm_hom,Category.assoc,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact congrArg ULift.down (congrFun (NatTrans.congr_app e (op ⦋n⦌)) x)

end GLCFoundations.FiberCone.Cospan.Terminal
