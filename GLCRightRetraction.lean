import GLCFlagRetraction
import GLCRightCone

/-!
# Retracting right mapping spaces of complexes onto their enriched Hom

The retraction is natural in both complexes. It also reflects the
existence of triangles with specified boundary in the enriched image.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.ConeTrack
open CoherentNerve.Right SimplicialModule MappingFiber

variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (F T : CochainComplex A ℤ) {E U : CochainComplex A ℤ}

abbrev enrichedMaps := SSet.uliftFunctor.{max u v}.obj (underlying (mappingModule k F T))

def intoRight : enrichedMaps k F T ⟶ rightMaps k T F :=
  letI := mappingSimplicialCategory (A := A) k
  toRight F T

def fromRight : rightMaps k T F ⟶ enrichedMaps k F T :=
  (rightIso k T F).hom ≫ SSet.uliftFunctor.map (Integration.retract (mappingModule k F T))

theorem intoRight_fromRight : intoRight k F T ≫ fromRight k F T = 𝟙 _ := by
  change (SSet.uliftFunctor.map (embed (underlying (mappingModule k F T))) ≫
    (rightIso k T F).inv) ≫ _ = _
  rw [fromRight, Category.assoc, Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp,
    Integration.embed_retract, CategoryTheory.Functor.map_id]

theorem fromRight_natural (a : mappingModule k F T ⟶ mappingModule k E U) :
    letI := mappingSimplicialCategory (A := A) k
    changeHom (X := F) (Y := T) (X' := E) (Y' := U) (underlyingMap a) ≫ fromRight k E U =
      fromRight k F T ≫ SSet.uliftFunctor.map (underlyingMap a) := by
  letI := mappingSimplicialCategory (A := A) k
  change ((rightIso k T F).hom ≫ SSet.uliftFunctor.map (flagsMap (underlyingMap a)) ≫
    (rightIso k U E).inv) ≫ _ = _
  rw [fromRight, fromRight, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    Category.assoc, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    Integration.retract_natural]

/-- The enriched covariant action lifts to a simplicial linear map by
tensoring on the left with the constant simplex of b. -/
def postLinear (b : T ⟶ U) : mappingModule k F T ⟶ mappingModule k F U where
  app j := ModuleCat.ofHom (((simplicialComp k F T U).app j).hom.comp
    (TensorProduct.mk k _ _ ((mappingUnitEquiv k T U b).app j PUnit.unit)))
  naturality := by
    letI := mappingSimplicialCategory (A := A) k
    intro j l θ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrFun ((((sHomFunctor (CochainComplex A ℤ)).obj (op F)).map b).naturality θ) x

def bothLinear (a : E ⟶ F) (b : T ⟶ U) : mappingModule k F T ⟶ mappingModule k E U :=
  restrict k T a ≫ postLinear k E T b

theorem bothLinear_eq (a : E ⟶ F) (b : T ⟶ U) :
    letI := mappingSimplicialCategory (A := A) k
    underlyingMap (bothLinear k F T a b) =
      ((sHomFunctor (CochainComplex A ℤ)).map a.op).app T ≫
        ((sHomFunctor (CochainComplex A ℤ)).obj (op E)).map b := by
  letI := mappingSimplicialCategory (A := A) k
  change underlyingMap (restrict k T a) ≫ underlyingMap (postLinear k E T b) = _
  rw [← precomposition]
  rfl

theorem fromRight_whisker (a : E ⟶ F) (b : T ⟶ U) :
    letI := mappingSimplicialCategory (A := A) k
    CoherentNerve.Right.whisker a b ≫ fromRight k E U =
      fromRight k F T ≫ SSet.uliftFunctor.map (underlyingMap (bothLinear k F T a b)) := by
  letI := mappingSimplicialCategory (A := A) k
  rw [CoherentNerve.Right.whisker, ← bothLinear_eq k F T a b]
  exact fromRight_natural k F T _

theorem intoRight_apply (n : ℕ) (x : (enrichedMaps k F T) _⦋n⦌) :
    (fromRight k F T).app _ ((intoRight k F T).app _ x) = x :=
  congrArg (fun a => a.app (op ⦋n⦌) x) (intoRight_fromRight k F T)

/-- A boundary in the enriched image fills in the right mapping space
if and only if the same boundary fills in the enriched space. -/
theorem boundary_iff (n : ℕ) (x : Fin (n+2) → (enrichedMaps k F T) _⦋n⦌) :
    (∃ a : (rightMaps k T F) _⦋n+1⦌, ∀ i,
      (rightMaps k T F).δ i a = (intoRight k F T).app _ (x i)) ↔
    ∃ a : (enrichedMaps k F T) _⦋n+1⦌, ∀ i, (enrichedMaps k F T).δ i a = x i := by
  constructor
  · rintro ⟨a,h⟩
    refine ⟨(fromRight k F T).app _ a, fun i => ?_⟩
    exact (congrFun ((fromRight k F T).naturality (SimplexCategory.δ i).op) a).symm.trans
      ((congrArg ((fromRight k F T).app _) (h i)).trans (intoRight_apply k F T n _))
  · rintro ⟨a,h⟩
    refine ⟨(intoRight k F T).app _ a, fun i => ?_⟩
    exact (congrFun ((intoRight k F T).naturality (SimplexCategory.δ i).op) a).symm.trans
      (congrArg ((intoRight k F T).app _) (h i))

/-- For squares whose data come from the enriched spaces, even the
relative extension problem along the actual boundary inclusion is
reflected by the comparison. The base map acts in both variables. -/
theorem boundary_lift_iff (n : ℕ) (a : E ⟶ F) (b : T ⟶ U)
    (x : (∂Δ[n] : SSet) ⟶ enrichedMaps k F T) (y : Δ[n] ⟶ enrichedMaps k E U) :
    letI := mappingSimplicialCategory (A := A) k
    (∃ z : Δ[n] ⟶ rightMaps k T F, ∂Δ[n].ι ≫ z = x ≫ intoRight k F T ∧
      z ≫ CoherentNerve.Right.whisker a b = y ≫ intoRight k E U) ↔
    ∃ z : Δ[n] ⟶ enrichedMaps k F T, ∂Δ[n].ι ≫ z = x ∧
      z ≫ SSet.uliftFunctor.map (underlyingMap (bothLinear k F T a b)) = y := by
  letI := mappingSimplicialCategory (A := A) k
  constructor
  · rintro ⟨z,h,h'⟩
    refine ⟨z ≫ fromRight k F T, ?_, ?_⟩
    · rw [← Category.assoc, h, Category.assoc, intoRight_fromRight, Category.comp_id]
    rw [Category.assoc, ← fromRight_whisker, ← Category.assoc, h', Category.assoc,
      intoRight_fromRight, Category.comp_id]
  · rintro ⟨z,h,h'⟩
    refine ⟨z ≫ intoRight k F T, ?_, ?_⟩
    · rw [← Category.assoc, h]
    have e := toRight_whisker a b
    rw [← bothLinear_eq k F T a b] at e
    change (z ≫ toRight F T) ≫ _ = y ≫ toRight E U
    rw [Category.assoc, ← e, ← Category.assoc, h']

/-- A based edge carrying the negative-degree class cannot become the
zeroth face of a triangle with two zero faces in the right mapping space. -/
theorem field_nonboundary :
    let V := ModuleCat.of k k
    let D := singleAt V 0
    let B := singleAt V (-1)
    let r := intoRight k D B
    ∃ e : Moore.basedEdges (fieldMappingSimplices k),
      Moore.edgeClass (fieldMappingSimplices k) e = normalizedFieldMappingClass k ∧
      ¬ ∃ t : (rightMaps k B D) _⦋2⦌, ∀ i : Fin 3,
        (rightMaps k B D).δ i t = r.app (op ⦋1⦌) (ULift.up (if i = 0 then e.val else 0)) := by
  intro V D B r
  obtain ⟨e,h,hn⟩ := fieldMapping_exists_nonboundary_edge k
  refine ⟨e,h,?_⟩
  intro ht
  let x : Fin 3 → (enrichedMaps k D B) _⦋1⦌ :=
    fun i => ULift.up (if i = 0 then e.val else (0 : (fieldMappingSimplices k) _⦋1⦌))
  obtain ⟨t,he⟩ := (boundary_iff k D B 1 x).mp ht
  exact hn ⟨t.down, congrArg ULift.down (he 1), congrArg ULift.down (he 2),
    congrArg ULift.down (he 0)⟩

end GLCFoundations.ConeTrack
