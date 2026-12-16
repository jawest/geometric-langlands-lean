import GLCSpanMalcev
import GLCSpanUnderComparison

/-! # The actual path fiber of postcomposition by the square contracts -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.ConeTrack
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule MappingFiber PathExtension EndpointPath
open scoped ZeroObject
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G : CochainComplex A ℤ} (f : F ⟶ G)
  [HasHomotopyCofiber f] [HasZeroObject (CochainComplex A ℤ)]
  (d : (fixedOpp k T f 0) _⦋0⦌) {n m : ℕ}


def moduleMalcev (M : SimplicialObject (ModuleCat.{u} k)) : Malcev (underlying M) where
  op {t} x y z := (show M.obj t from x) - (show M.obj t from y) + (show M.obj t from z)
  natural {s t} θ x y z := by
    change _ = (M.map θ).hom ((show M.obj s from x) - (show M.obj s from y) + (show M.obj s from z))
    rw [map_add,map_sub]
    rfl
  left {t} x y := by
    change (show M.obj t from x) - (show M.obj t from x) + (show M.obj t from y) = _
    rw [sub_self,zero_add]
  right {t} x y := sub_add_cancel (show M.obj t from x) (show M.obj t from y)

def mappingSide :
    letI := mappingSimplicialCategory (A := A) k
    LinearSide f T := by
  letI := mappingSimplicialCategory (A := A) k
  refine ⟨moduleMalcev k (mappingModule k G T), moduleMalcev k (mappingModule k F T),?_⟩
  intro t a b c r
  have h (x : (sHom G T).obj t) : r x = ((restrict k T f).app t).hom x :=
    congrFun (NatTrans.congr_app (precomposition k T f) t) x
  rw [h,h,h,h]
  dsimp only [moduleMalcev]
  rw [map_add,map_sub]

def squareSplit : Under.Split (squareMap k T f) :=
  letI := mappingSimplicialCategory (A := A) k
  ⟨(mappingSide k T f).malcev (mappingSide k T (0 : F ⟶ (0 : CochainComplex A ℤ))) rfl,
    squareInverse k T f,squareReverse k T f,squareMap_inverse k T f,
    squareReverse_start k T f,squareReverse_end k T f⟩

theorem squareFiber_contractible :
    ∃ (p : 𝟙_ SSet.{max u v} ⟶ squareFiber k T f d)
      (H : squareFiber k T f d ⊗ I ⟶ squareFiber k T f d),
      endpoint _ 0 ≫ H = ChosenFiniteProducts.toUnit _ ≫ p ∧ endpoint _ 1 ≫ H = 𝟙 _ :=
  ⟨(squareSplit k T f).center d, (squareSplit k T f).contract d,
    (squareSplit k T f).contract_start d, (squareSplit k T f).contract_end d⟩

end GLCFoundations.ConeTrack
