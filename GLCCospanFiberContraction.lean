import GLCCospanPinch
import GLCSpanExContraction

/-! # Contracting the based path fiber of the fixed-source comparison -/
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

def linearSide :
    letI := mappingSimplicialCategory (A := A) k
    LinearSide f.op (op T) := by
  letI := mappingSimplicialCategory (A := A) k
  refine ⟨ConeTrack.moduleMalcev k (mappingModule k T F),
    ConeTrack.moduleMalcev k (mappingModule k T G),?_⟩
  intro t a b c r
  have h (x : (sHom T F).obj t) : r x = ((FiberCone.push k T f).app t).hom x :=
    congrFun (NatTrans.congr_app (postcomposition k T f) t) x
  rw [h,h,h,h]
  dsimp only [ConeTrack.moduleMalcev]
  rw [map_add,map_sub]

def transportMalcev {S R : SSet.{u}} (p : S ≅ R) (M : Malcev R) : Malcev S where
  op {t} x y z := p.inv.app t (M.op (p.hom.app t x) (p.hom.app t y) (p.hom.app t z))
  natural {r s} θ x y z := by
    have e (a : S.obj r) : p.hom.app s (S.map θ a) = R.map θ (p.hom.app r a) :=
      congrFun (p.hom.naturality θ) a
    rw [e,e,e,M.natural]
    exact congrFun (p.inv.naturality θ) _
  left {t} x y := by rw [M.left]; exact congrFun (NatTrans.congr_app p.hom_inv_id t) y
  right {t} x y := by rw [M.right]; exact congrFun (NatTrans.congr_app p.hom_inv_id t) x

variable [HasHomotopyCofiber f] (d : (Cospan.fixed k T f 0) _⦋0⦌)

def split : Under.Split (squareMap k T f) :=
  letI := mappingSimplicialCategory (A := A) k
  ⟨transportMalcev (reflect k T f 0)
      ((linearSide k T f).malcev (linearSide k T (0 : (0 : CochainComplex A ℤ) ⟶ G)) rfl),
    squareInverse k T f,(squareReverse k T f).hom,squareMap_inverse k T f,
    (squareReverse k T f).start,(squareReverse k T f).finish⟩

theorem path_contractible : Reflection.contracts (fiberAt k T f d) :=
  ⟨(split k T f).center d,(split k T f).contract d,
    (split k T f).contract_start d,(split k T f).contract_end d⟩

theorem target_contractible : Reflection.contracts (Ex.{u,max u v} (fiberAt k T f d)) := by
  obtain ⟨p,h,e₀,e₁⟩ := path_contractible k T f d
  exact ⟨exCenter p,exHomotopy h,ex_start p h e₀,ex_end h e₁⟩

end GLCFoundations.FiberCone.Cospan.Terminal
