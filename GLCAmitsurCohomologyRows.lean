import GLCAmitsurFixedPropagation
import Mathlib.Algebra.Homology.Linear
import GLCAmitsurAugmentation
import GLCAmitsurCofaceCancellation
import GLCFirstQuadrantElimination
import GLCAmitsurOppositeVertex

/-! A strict semilinear cochain diagram induces a strict semilinear
row on actual Mathlib cohomology. -/
open CategoryTheory
open scoped BigOperators
namespace GLCAmitsurCohomologyRows
open GLCAmitsurCofaceAlgebra GLCAmitsurFixedPropagation GLCAmitsurAugmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

abbrev Complex (R : Type u) [CommRing R] := CochainComplex (ModuleCat.{u} R) ℕ
local notation "C" => Complex A
abbrev hFunctor (R : Type u) [CommRing R] := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ)
local notation "H" => hFunctor A

/-- Scalar multiplication on chain maps induces scalar multiplication
on the actual short-complex homology map. -/
theorem cohomology_smul {X Y : C} (a : A) (f : X ⟶ Y) (q : ℕ) :
    (H q).map (a • f) = a • (H q).map f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x,hx,rfl⟩ := cycleClass_lift X q z
  obtain ⟨hy, hf⟩ := cycleClass_map X Y f q x hx
  obtain ⟨hy', hf'⟩ := cycleClass_map X Y (a • f) q x hx
  change HomologicalComplex.homologyMap (a • f) q (cycleClass X q x hx) =
    a • HomologicalComplex.homologyMap f q (cycleClass X q x hx)
  rw [hf, hf']
  have hr : cycleRep Y q ((a • f).f q x) hy' = a • cycleRep Y q (f.f q x) hy := by
    apply (ModuleCat.mono_iff_injective (Y.iCycles q)).mp inferInstance
    change Y.iCycles q (cycleRep Y q ((a • f).f q x) hy') =
      (Y.iCycles q).hom (a • cycleRep Y q (f.f q x) hy)
    rw [map_smul, iCycles_cycleRep, iCycles_cycleRep]
    rfl
  change (Y.homologyπ q) (cycleRep Y q ((a • f).f q x) hy') =
    a • (Y.homologyπ q) (cycleRep Y q (f.f q x) hy)
  rw [hr, map_smul]

/-- A strict diagram of cochains over the actual positive tensor powers,
recording the scalar actions as algebra maps into chain endomorphisms. -/
structure Diagram where
  obj : ℕ → C
  face (n : ℕ) : Fin (n+2) → (obj n ⟶ obj (n+1))
  face_comm (n : ℕ) (i j : Fin (n+2)) (hij : i ≤ j) :
    face n i ≫ face (n+1) j.succ = face n j ≫ face (n+1) i.castSucc
  action (n : ℕ) : power A B (n+1) →ₐ[A] End (obj n)
  respects (n : ℕ) (i : Fin (n+2)) (p : power A B (n+1)) :
    action n p ≫ face n i =
      face n i ≫ action (n+1) (GLCAmitsurCofaceAlgebra.face A B (n+1) i p)

variable {A B} (D : Diagram A B)

/-- Cohomology preserves the scalar action, including the original
base-scalar algebra map. -/
def cohomologyAction (n q : ℕ) : power A B (n+1) →ₐ[A] Module.End A ((H q).obj (D.obj n)) where
  toFun p := ((H q).map (D.action n p)).hom
  map_zero' := by rw [map_zero, Functor.map_zero]; rfl
  map_one' := by
    rw [map_one]
    change ((H q).map (𝟙 (D.obj n))).hom = _
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_add' p r := by rw [map_add, Functor.map_add]; rfl
  map_mul' p r := by
    rw [map_mul]
    change ((H q).map (D.action n r ≫ D.action n p)).hom = _
    rw [Functor.map_comp]
    rfl
  commutes' a := by
    rw [(D.action n).commutes]
    change ((H q).map (a • 𝟙 (D.obj n))).hom = _
    rw [cohomology_smul, CategoryTheory.Functor.map_id]
    rfl

/-- The actual fixed-class input row, at a specified cohomological degree. -/
def cohomologyRow (q : ℕ) : SemilinearFaces A B where
  obj n := (H q).obj (D.obj n)
  face n i := ((H q).map (D.face n i)).hom
  face_comm n i j h := by
    have hh := congrArg (fun f => ((H q).map f).hom) (D.face_comm n i j h)
    simpa only [Functor.map_comp, ModuleCat.hom_comp] using hh
  action n := cohomologyAction D n q
  respects n i p x := by
    have hh := congrArg (fun f => ((H q).map f).hom) (D.respects n i p)
    simpa only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] using
      LinearMap.congr_fun hh x

/-- Alternating sum on chain maps, before taking cohomology. -/
def differential (n : ℕ) : D.obj n ⟶ D.obj (n+1) :=
  ∑ i : Fin (n+2), (-1 : A)^i.val • D.face n i

theorem differential_square (n : ℕ) :
    differential D n ≫ differential D (n+1) = 0 := by
  simp only [differential, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, Finset.smul_sum, smul_smul, ← pow_add]
  rw [Finset.sum_comm]
  change (∑ i : Fin (n+1+1), ∑ j : Fin (n+1+2),
    (-1 : A)^(j.val+i.val) • (D.face n i ≫ D.face (n+1) j)) = 0
  let g (x : Fin (n+2) × Fin (n+3)) :=
    (-1 : A)^(x.2.val+x.1.val) • (D.face n x.1 ≫ D.face (n+1) x.2)
  change (∑ i : Fin (n+2), ∑ j : Fin (n+3), g (i,j)) = 0
  rw [← Finset.sum_product Finset.univ Finset.univ g, Finset.univ_product_univ]
  apply GLCAmitsurCofaceCancellation.cancelPairs
  intro i j hij
  change (-1 : A)^(j.val+1+i.val) • (D.face n i ≫ D.face (n+1) j.succ) =
    -((-1 : A)^(i.val+j.val) • (D.face n j ≫ D.face (n+1) i.castSucc))
  rw [D.face_comm n i j hij, show j.val+1+i.val = i.val+j.val+1 by omega, pow_succ,
    mul_neg_one, neg_smul]

/-- The strict cochain diagram gives an actual first-quadrant bicomplex. -/
def bicomplex : HomologicalComplex₂ (ModuleCat.{u} A) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  CochainComplex.of D.obj (differential D) (differential_square D)

theorem differential_cohomology (n q : ℕ) :
    (H q).map (differential D n) =
      ModuleCat.ofHom ((cohomologyRow D q).differential n) := by
  rw [differential, CategoryTheory.Functor.map_sum]
  simp only [cohomology_smul]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((∑ i : Fin (n+2), (-1 : A)^i.val • (H q).map (D.face n i)).hom) x =
    ((∑ i : Fin (n+2), (-1 : A)^i.val • ((H q).map (D.face n i)).hom) x)
  simp only [ModuleCat.hom_sum, ModuleCat.hom_smul]

theorem verticalRow_d (n q : ℕ) :
    (GLCFirstQuadrantCoordinates.verticalHomologyRow (bicomplex D) q).d n (n+1) =
      ModuleCat.ofHom ((cohomologyRow D q).differential n) := by
  rw [GLCFirstQuadrantCoordinates.verticalHomologyRow_d]
  change HomologicalComplex.homologyMap ((CochainComplex.of D.obj _ _).d n (n+1)) q = _
  rw [CochainComplex.of_d]
  exact differential_cohomology D n q

open GLCAmitsurFrontCartesian GLCAmitsurOppositeVertex
attribute [local instance] GLCAmitsurTotal.upNatSigns

theorem positiveExact_of_cohomology [Module.FaithfullyFlat A B]
    (front : ∀ q n, IsIso (frontAdjoint (cohomologyRow D q) n))
    (opposite : ∀ q, IsIso (oppositeAdjoint (cohomologyRow D q))) :
    GLCFirstQuadrantElimination.PositiveExact (bicomplex D) := by
  intro p q
  rw [HomologicalComplex.exactAt_iff' _ p (p+1) (p+1+1)
    (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl), ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  change Function.Exact ((GLCFirstQuadrantCoordinates.verticalHomologyRow (bicomplex D) q).d p (p+1))
    ((GLCFirstQuadrantCoordinates.verticalHomologyRow (bicomplex D) q).d (p+1) (p+1+1))
  rw [verticalRow_d, verticalRow_d]
  letI := opposite q
  exact cartesianExact (cohomologyRow D q) (front q) p

/-- The actual first-quadrant total edge is an isomorphism to the
vertex equalizer whenever the indicated cohomology adjoints are isos. -/
theorem edge_of_cohomology [Module.FaithfullyFlat A B]
    (front : ∀ q n, IsIso (frontAdjoint (cohomologyRow D q) n))
    (opposite : ∀ q, IsIso (oppositeAdjoint (cohomologyRow D q))) (q : ℕ) :
    IsIso (GLCFirstQuadrantCoordinates.edgeToKernel (bicomplex D) q) :=
  GLCFirstQuadrantElimination.edgeToKernel_isIso (bicomplex D)
    (positiveExact_of_cohomology D front opposite) q

end
end GLCAmitsurCohomologyRows
