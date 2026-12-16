import GLCCospanAction
import GLCFiberSign

/-! # A nondegenerate edge of actual cospan cones

The reflected flag of the left three-simplex yields the earlier
two-simplex with coefficient −1. Degeneracies cannot do this.
-/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex CochainComplex.HomComplex
open scoped ZeroObject
set_option warningAsError true
noncomputable section

namespace GLCFoundations.FiberCone.Cospan
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open SimplicialModule PathPrism
open ConeTrack (rightMaps rightIso enrichedMaps intoRight fromRight intoRight_fromRight)

abbrev line := singleAt (ModuleCat.of ℚ ℚ) 0
abbrev shifted := line⟦(-2 : ℤ)⟧
abbrev z : line ⟶ line := 0

def input := (ULift.up (testEdge z ℚ) : (enrichedMaps ℚ shifted (obj z)) _⦋1⦌)

def coneEdge : (fixed ℚ shifted z 0) _⦋1⦌ :=
  (intoRight ℚ shifted (obj z) ≫ squareMap ℚ shifted z).app (op ⦋1⦌) input

/-- Read an actual mixed flag from the left three-simplex. -/
def sample (x : (fixed ℚ shifted z 0) _⦋1⦌) : (mappingModule ℚ shifted line) _⦋2⦌ := by
  letI := mappingSimplicialCategory (A := ModuleCat.{0} ℚ) ℚ
  exact (Span.track ((reflect ℚ shifted z 0).hom.app (op ⦋1⦌) x).left (first 1)).app (op ⦋2⦌)
    ((leg (first 1)).σ 0 (stairs 1),step (0 : Fin 2))

theorem sample_input (x : (enrichedMaps ℚ shifted (obj z)) _⦋1⦌) :
    sample ((intoRight ℚ shifted (obj z) ≫ squareMap ℚ shifted z).app (op ⦋1⦌) x) =
    (FiberCone.whisker ℚ shifted z).app (op ⦋2⦌)
      (((mappingModule ℚ shifted (obj z)).σ 0).hom x.down,step (0 : Fin 2)) := by
  letI := mappingSimplicialCategory (A := ModuleCat.{0} ℚ) ℚ
  let y := (intoRight ℚ shifted (obj z)).app (op ⦋1⦌) x
  change (Span.track ((squareMap ℚ shifted z ≫ (reflect ℚ shifted z 0).hom).app (op ⦋1⦌) y).left
    (first 1)).app (op ⦋2⦌) ((leg (first 1)).σ 0 (stairs 1),step (0 : Fin 2)) = _
  rw [reflect_squareMap,squareMap_track]
  have e : intoRight ℚ shifted (obj z) ≫ (rightIso ℚ (obj z) shifted).hom =
      SSet.uliftFunctor.map (embed (underlying (mappingModule ℚ shifted (obj z)))) := by
    change (_ ≫ (rightIso ℚ (obj z) shifted).inv) ≫ _ = _
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rfl
  have ey : inFlag ℚ shifted z y = (embed (underlying (mappingModule ℚ shifted (obj z)))).app
      (op ⦋1⦌) x.down := congrArg ULift.down (congrFun (NatTrans.congr_app e _) x)
  rw [ey]
  let X := underlying (mappingModule ℚ shifted (obj z))
  let a := ((embed X).app (op ⦋1⦌) x.down).maps (first 1)
  have h : a.app _ (stairs 1) = x.down := by
    change X.map (cut (stairs 1)).op x.down = _
    rw [cut_stairs,op_id,FunctorToTypes.map_id_apply]
  have q := congrFun (a.naturality (SimplexCategory.σ (0 : Fin 2)).op) (stairs 1)
  change a.app _ ((leg (first 1)).σ 0 (stairs 1)) = X.map _ (a.app _ (stairs 1)) at q
  rw [h] at q
  exact congrArg (fun b => (FiberCone.whisker ℚ shifted z).app (op ⦋2⦌) (b,step (0 : Fin 2))) q

theorem coneEdge_signed : sample coneEdge = testPrism z ℚ := sample_input input

theorem coneEdge_nondegenerate (v : (fixed ℚ shifted z 0) _⦋0⦌) :
    (fixed ℚ shifted z 0).σ 0 v ≠ coneEdge := by
  intro hv
  let a := intoRight ℚ shifted (obj z) ≫ squareMap ℚ shifted z
  let b := squareInverse ℚ shifted z ≫ fromRight ℚ shifted (obj z)
  have e : a ≫ b = 𝟙 _ := by
    unfold a b
    rw [Category.assoc,← Category.assoc (squareMap _ _ _),squareMap_inverse,
      Category.id_comp,intoRight_fromRight]
  have hh : (enrichedMaps ℚ shifted (obj z)).σ 0 (b.app _ v) = input := by
    refine (congrFun (b.naturality (SimplexCategory.σ (0 : Fin 1)).op) v).symm.trans ?_
    change b.app _ ((fixed ℚ shifted z 0).σ 0 v) = _
    rw [hv]
    exact congrFun (NatTrans.congr_app e _) input
  have he : ((mappingModule ℚ shifted (obj z)).σ 0).hom (b.app _ v).down = testEdge z ℚ :=
    congrArg ULift.down hh
  have hz := line_sign.2.1
  apply hz
  let e₀ := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
  change (e₀.inv ≫ ((simplexRead ℚ shifted line 2).hom (testPrism z ℚ)).v 2 0 (by decide) ≫
    e₀.hom).hom (1 : ℚ) = (0 : ℚ)
  rw [testPrism,prism_first,← he,simplexRead_degenerate,Cochain.zero_comp,Cochain.zero_v,
    zero_comp,comp_zero,ModuleCat.hom_zero,LinearMap.zero_apply]

end GLCFoundations.FiberCone.Cospan
