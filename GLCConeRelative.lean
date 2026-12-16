import GLCConePrism

/-!
# Relative simplicial homotopy for the coherent cone comparison

Integrating the whiskered path gives the connective cone witness strictly.
Pulling back the endpoint homotopy along the cocone map then compares the
two maps through a cylinder constant over the restriction to G.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.ConeTrack
open SimplicialModule PathExtension MappingFiber EndpointPath

variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] (T : CochainComplex A ℤ)
  {F G : CochainComplex A ℤ} (f : F ⟶ G) [HasHomotopyCofiber f]

/-- The prism inverse recovers the original map out of the cone in all degrees. -/
theorem coconeMap_inverse :
    coconeMap k T f ≫ endpointInverse k T f = 𝟙 _ := by
  have sq : IsPullback (underlyingMap (restrict k T (mappingCone.inr f)))
      (underlyingMap (MappingFiber.witness k T f)) (underlyingMap (restrict k T f))
      (underlyingMap (projection (linearHomComplex k F T))) := sset_pullback k T f
  apply sq.hom_ext
  · rw [Category.assoc, endpointInverse_fst, coconeMap_fst, Category.id_comp]
  rw [Category.assoc, endpointInverse_snd, ← Category.assoc, Category.id_comp]
  apply inverse_eq
  · erw [← sq.w, Category.assoc, ← pullback.condition, ← Category.assoc, coconeMap_fst]
  intro n x
  erw [coconeMap_run k T f]
  exact (whisker_prism k T f x).trans (witness_slot_signed k T f x).symm

private abbrev maps := underlying (mappingModule k (mappingCone f) T)

/-- The relative cylinder from the contraction comparison to the actual cocone map. -/
def relative : maps k T f ⊗ I ⟶ endpointFiber k T f :=
  (coconeMap k T f ▷ I) ≫ (endpointRightHomotopy k T f).hom

theorem relative_start :
    endpoint (maps k T f) 0 ≫ relative k T f = endpointComparison k T f := by
  rw [relative, ← Category.assoc, show endpoint _ 0 ≫ (coconeMap k T f ▷ I) =
    coconeMap k T f ≫ endpoint _ 0 from rfl, Category.assoc,
    (endpointRightHomotopy k T f).start, ← Category.assoc, coconeMap_inverse, Category.id_comp]

theorem relative_finish :
    endpoint (maps k T f) 1 ≫ relative k T f = coconeMap k T f := by
  rw [relative, ← Category.assoc, show endpoint _ 1 ≫ (coconeMap k T f ▷ I) =
    coconeMap k T f ≫ endpoint _ 1 from rfl, Category.assoc,
    (endpointRightHomotopy k T f).finish, Category.comp_id]

theorem relative_over :
    relative k T f ≫ pullback.fst _ _ =
      hold _ ≫ underlyingMap (restrict k T (mappingCone.inr f)) := by
  rw [relative, Category.assoc, (endpointRightHomotopy k T f).over, ← Category.assoc,
    show (coconeMap k T f ▷ I) ≫ hold _ = hold _ ≫ coconeMap k T f from rfl,
    Category.assoc, coconeMap_fst]

end GLCFoundations.ConeTrack
