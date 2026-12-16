import GLCCospanFull
import GLCCospanSign

/-! # A signed nondegenerate edge in the full category of cospan cones -/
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

def includeAt : Cospan.fixed k T f 0 ⟶ full k f :=
  letI := mappingSimplicialCategory (A := A) k
  Reflection.inclusion (edge f) (edge (0 : (0 : CochainComplex A ℤ) ⟶ G)) (Right.point T)

theorem includeAt_injective (n : ℕ) : Function.Injective ((includeAt k T f).app (op ⦋n⦌)) := by
  intro x y h
  apply Pair.ext <;> apply Wing.ext
  · exact congrArg Joined.left h
  exact congrArg Joined.right h

theorem reflect_degeneracy (x : (Cospan.fixed k T f 0) _⦋1⦌) (y : (full k f) _⦋0⦌)
    (h : (full k f).σ 0 y = (includeAt k T f).app _ x) :
    (Cospan.fixed k T f 0).σ 0 ((Cospan.fixed k T f 0).δ 0 x) = x := by
  apply includeAt_injective k T f 1
  let p := includeAt k T f
  refine (congrFun (p.naturality (SimplexCategory.σ (0 : Fin 1)).op) _).trans ?_
  refine (congrArg ((full k f).σ 0) (congrFun (p.naturality (SimplexCategory.δ (0 : Fin 2)).op) x)).trans ?_
  change (full k f).σ 0 ((full k f).δ 0 ((includeAt k T f).app _ x)) = _
  rw [← h]
  exact congrArg ((full k f).σ 0) (congrFun ((full k f).δ_comp_σ_self (i := (0 : Fin 1))) y)

def fullEdge : (full ℚ z) _⦋1⦌ := (includeAt ℚ shifted z).app _ coneEdge

theorem fullEdge_nondegenerate (y : (full ℚ z) _⦋0⦌) : (full ℚ z).σ 0 y ≠ fullEdge :=
  fun h => coneEdge_nondegenerate _ (reflect_degeneracy ℚ shifted z coneEdge y h)

/-- Every fixed-source lift of this pair of three-simplices reads as −1. -/
theorem fullEdge_sign (x : (Cospan.fixed ℚ shifted z 0) _⦋1⦌)
    (hx : (includeAt ℚ shifted z).app _ x = fullEdge) :
    let e := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
    let u := ((simplexRead ℚ shifted line 2).hom (Cospan.sample x)).v 2 0 (by decide)
    let c := (e.inv ≫ u ≫ e.hom).hom (1 : ℚ)
    c = -1 ∧ c ≠ 0 ∧ c ≠ 1 := by
  have h : x = coneEdge := includeAt_injective ℚ shifted z 1 hx
  rw [h,coneEdge_signed]
  exact line_sign

end GLCFoundations.FiberCone.Cospan.Terminal
