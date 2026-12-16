import GLCCospanFixed
import GLCFiberRight
import GLCSpanDeformation

/-! # Reading the cospan in the enriched opposite

Subtract the interval on the zero branch. The remaining path goes from
zero to the postcomposition of the first arm by f.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FiberCone.Cospan
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open SimplicialModule PathExtension EndpointPath
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G Z : CochainComplex A ℤ} (f : F ⟶ G)
  {n m : ℕ} {i j : V.{u} n}


def fixed (Z : CochainComplex A ℤ) : SSet.{max u v} :=
  letI := mappingSimplicialCategory (A := A) k
  Reflection.cones (edge f) (edge (0 : Z ⟶ G)) (point T)

def dualFiber (Z : CochainComplex A ℤ) : SSet.{max u v} :=
  letI := mappingSimplicialCategory (A := A) k
  Span.fiber (edge f.op) (edge (0 : Z ⟶ G).op) (point (op T))

def reflect (Z : CochainComplex A ℤ) : fixed k T f Z ≅ dualFiber k T f Z :=
  letI := mappingSimplicialCategory (A := A) k
  Reflection.cospanIso f (0 : Z ⟶ G) T

private theorem unit_zero (t : SimplexCategoryᵒᵖ) :
    (mappingUnitEquiv k Z G 0).app t PUnit.unit = (0 : (mappingModule k Z G).obj t) := by
  letI := mappingSimplicialCategory (A := A) k
  let θ := (SimplexCategory.const t.unop ⦋0⦌ 0).op
  have h : (mappingUnitEquiv k Z G 0).app t PUnit.unit =
      ((mappingModule k Z G).map θ).hom ((mappingUnitEquiv k Z G 0).app (op ⦋0⦌) PUnit.unit) :=
    congrFun ((mappingUnitEquiv k Z G 0).naturality θ) PUnit.unit
  rw [h, mappingUnitEquiv_vertex, map_zero, map_zero]

theorem zero_comp_apply (t : SimplexCategoryᵒᵖ) (x : (mappingModule k T Z).obj t) :
    ((mappingSSetEnrichment k).comp T Z G).app t
      (x,(mappingUnitEquiv k Z G 0).app t PUnit.unit) = (0 : (mappingModule k T G).obj t) := by
  letI := mappingSimplicialCategory (A := A) k
  rw [unit_zero]
  change composeSimplex k T Z G (n := t.unop.len) 0 x = 0
  rw [composeSimplex, TensorProduct.zero_tmul, map_zero]

section
variable (z : (dualFiber k T f Z) _⦋n⦌)

def difference (i : V.{u} n) : leg i ⊗ I ⟶ underlying (mappingModule k T G) :=
  letI := mappingSimplicialCategory (A := A) k
  diff (mappingModule k T G) (track z.left i) (track z.right i)

theorem difference_start :
    endpoint _ 0 ≫ difference k T f z i = zeroOn _ _ := by
  letI := mappingSimplicialCategory (A := A) k
  apply NatTrans.ext
  funext t a
  change (show (mappingModule k T G).obj t from (track z.left i).app t (a,clock t 0)) -
    (show (mappingModule k T G).obj t from (track z.right i).app t (a,clock t 0)) = 0
  rw [track_shared z a, sub_self]

theorem difference_end :
    letI := mappingSimplicialCategory (A := A) k

    endpoint _ 1 ≫ difference k T f z i = arm z.left i ≫ underlyingMap (push k T f) := by
  letI := mappingSimplicialCategory (A := A) k
  rw [← postcomposition]
  apply NatTrans.ext
  funext t a
  change (show (mappingModule k T G).obj t from (track z.left i).app t (a,clock t 1)) -
    (show (mappingModule k T G).obj t from (track z.right i).app t (a,clock t 1)) = _
  rw [track_end,track_end]
  erw [zero_comp_apply (G := G) k T t ((arm z.right i).app t a),sub_zero]
  rfl

def toEndpoint (i : V.{u} n) : leg i ⟶ endpointFiber k T f :=
  letI := mappingSimplicialCategory (A := A) k
  toFiber _ (arm z.left i) (pack _ (difference k T f z i) (difference_start k T f z))
    (by rw [pack_last, difference_end])

theorem toEndpoint_arm :
    letI := mappingSimplicialCategory (A := A) k
    toEndpoint k T f z i ≫ pullback.fst _ _ = arm z.left i :=
  toFiber_fst _ _ _ _

theorem toEndpoint_run :
    run ((toEndpoint k T f z i ≫ pullback.snd _ _) ≫ incl (mappingModule k T G)) =
      difference k T f z i := by
  letI := mappingSimplicialCategory (A := A) k
  rw [toEndpoint, toFiber_snd, pack_incl, run_transpose]

variable {S : SSet.{u}}

theorem toEndpoint_eq (p : S ⟶ leg i) (q : S ⟶ endpointFiber k T f)
    (h : letI := mappingSimplicialCategory (A := A) k
         p ≫ arm z.left i = q ≫ pullback.fst _ _)
    (e : (p ▷ I) ≫ difference k T f z i =
      run ((q ≫ pullback.snd _ _) ≫ incl (mappingModule k T G))) :
    p ≫ toEndpoint k T f z i = q := by
  letI := mappingSimplicialCategory (A := A) k
  apply pullback.hom_ext
  · rw [Category.assoc, toEndpoint_arm, h]
  apply based_ext
  rw [Category.assoc p, Category.assoc p, run_pre, toEndpoint_run, e]

private def second (P Q : SSet.{u}) : P ⊗ Q ⟶ Q where
  app _ x := x.2
  naturality _ _ _ := rfl

theorem toEndpoint_prepend :
    sHomComp (pt (old i)) (pt (old j)) (pt (endPt n)) ≫ toEndpoint k T f z i =
      second _ _ ≫ toEndpoint k T f z j := by
  letI := mappingSimplicialCategory (A := A) k
  apply toEndpoint_eq
  · rw [Category.assoc,toEndpoint_arm]
    apply NatTrans.ext
    funext t a
    exact value_join z.left (d := 1) (at_mid z.left) a.1 a.2 (clock _ 0)
  rw [Category.assoc,Category.assoc,run_pre,← Category.assoc,toEndpoint_run]
  apply NatTrans.ext
  funext t a
  exact congrArg₂ (fun x y : (mappingModule k T G).obj t => x-y)
    (value_join z.left (d := 0) (at_src z.left) a.1.1 a.1.2 a.2)
    (value_join z.right (d := 0) (at_src z.right) a.1.1 a.1.2 a.2)

def endpointFamily : Family (endpointFiber k T f) n where
  maps := toEndpoint k T f z
  prepend i j t a b :=
    congrFun (NatTrans.congr_app (toEndpoint_prepend (i := i) (j := j) k T f z) t) (a,b)

theorem endpointFamily_pull (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    endpointFamily k T f ((dualFiber k T f Z).map θ.op z) = Family.reindex θ (endpointFamily k T f z) := by
  letI := mappingSimplicialCategory (A := A) k
  apply Family.ext
  funext x
  symm
  dsimp only [endpointFamily, Family.reindex]
  apply toEndpoint_eq
  · rw [toEndpoint_arm]
    apply NatTrans.ext
    funext t a
    exact (value_pull z.left (d := 1) (x := x) θ (at_mid z.left) (at_mid _) a (clock _ 0)).symm
  rw [toEndpoint_run]
  apply NatTrans.ext
  funext t a
  exact congrArg₂ (fun x y : (mappingModule k T G).obj t => x-y)
    (value_pull z.left (d := 0) (x := x) θ (at_src z.left) (at_src _) a.1 a.2).symm
    (value_pull z.right (d := 0) (x := x) θ (at_src z.right) (at_src _) a.1 a.2).symm

/-- The target is the same flag model of the standard endpoint pullback
used by the previously checked right mapping-space comparison. -/
def compareFlags (Z : CochainComplex A ℤ) : dualFiber k T f Z ⟶ rightFiber k T f where
  app _ z := ULift.up (endpointFamily k T f z)
  naturality r s θ := by
    funext z
    apply ULift.ext
    exact endpointFamily_pull (Z := Z) (n := r.unop.len) (m := s.unop.len) k T f z (arr θ.unop)

end
end GLCFoundations.FiberCone.Cospan
