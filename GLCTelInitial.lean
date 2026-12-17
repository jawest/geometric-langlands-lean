import GLCTelRetract

/-! The signed cone gives an initial vertex of the full simplicial set of cocones on the countable spine. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
open Sums
open PathExtension EndpointPath
open scoped ZeroObject
variable {F : ℕ → Ch k} {f : ∀ j, F j ⟶ F (j+1)}
open CochainComplex HomologicalComplex
variable (f)

def seed : Pairing (point (telescope f)) (diff f) where
  l := ⟨ConeTrack.coneTriangle k (diff f),(ConeTrack.squarePoint k (diff f)).left.front,
    simplicialNerveVertices.injective rfl⟩
  r := ⟨ConeTrack.zeroTriangle k (diff f),(ConeTrack.squarePoint k (diff f)).right.front,
    simplicialNerveVertices.injective rfl⟩
  common := Cell.ext (ConeTrack.squarePoint k (diff f)).shared

theorem edge_zero (X Y : Ch k) (t : SimplexCategoryᵒᵖ) :
    (eHomEquiv SSet (0 : X ⟶ Y)).app t PUnit.unit = nilAt X Y t := by
  let θ := (SimplexCategory.const t.unop ⦋0⦌ 0).op
  have h : (mappingUnitEquiv k X Y 0).app t PUnit.unit =
      ((mappingModule k X Y).map θ).hom ((mappingUnitEquiv k X Y 0).app (op ⦋0⦌) PUnit.unit) :=
    congrFun ((mappingUnitEquiv k X Y 0).naturality θ) PUnit.unit
  change (mappingUnitEquiv k X Y 0).app t PUnit.unit = (0 : el X Y t)
  rw [h,mappingUnitEquiv_vertex,map_zero,map_zero]

theorem seed_empty : (seed f).r.film = emptyFilm _ _ := by
  apply Film.ext
  funext i
  have e : i = first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  subst i
  apply NatTrans.ext
  funext t p
  change (eHomEquiv SSet ((0 : sum F ⟶ (0 : Ch k)) ≫ (0 : (0 : Ch k) ⟶ telescope f))).app t
    PUnit.unit = _
  rw [Limits.zero_comp]
  exact edge_zero _ _ _

def cocone : (CoconeSpace f) _⦋0⦌ := knit (seed f).project

theorem image : (toSpan f).app _ (cocone f) = ConeTrack.coneCocone k (diff f) := by
  change (unpack (knit (seed f).project)).embed.joined = _
  erw [unpack_knit,Pairing.centered _ (seed_empty f)]
  rfl

theorem colimit : IsColimitVertex (sequence f) (cocone f) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  apply initial_of_retract (toSpan f) (toSequence f) (retraction f) _ _ (Assembly.under_quasi _)
  rw [image]
  exact ConeTrack.cone_initial k (diff f)

end GLCFoundations.FieldStages.Weights.Telescope
