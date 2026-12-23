import GLCFaceStageExtension
import GLCAmitsurStagePropagation
import GLCAmitsurTotalDetect

open CategoryTheory
namespace GLCFaceStageCartesian
open GLCSimplexFaces GLCFaceStageExtension GLCAmitsurCohomologyRows
open GLCAmitsurStageComplex GLCAmitsurCanonicalDiagram GLCAmitsurCanonicalFunctor
open GLCAmitsurCanonicalCartesian GLCAmitsurTotalNaturality GLCAmitsurStagePropagation
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

theorem canonical_stageMap_quasiIso [Module.FaithfullyFlat A B]
    {K L : Complex A} (f : K ⟶ L) [QuasiIso f] (p : ℕ) :
    QuasiIso (stageMap (canonicalMap (B := B) f) p) := by
  let hK := (cartesian (B := B) K).property
  let hL := (cartesian (B := B) L).property
  have hT := (totalMap_canonical_quasiIso_iff (B := B) f).mpr inferInstance
  have h₀ := (GLCAmitsurTotalDetect.totalMap_quasiIso_iff_vertex hK hL
    (canonicalMap (B := B) f)).mp hT
  exact stageMap_all (canonicalMap (B := B) f) hK.1 hL.1 h₀ p

variable (U : Faces ⥤ Complex A)

theorem twist_adjoint (p : ℕ) (i : Fin (p+2)) :
    stageAdjoint (twist (B := B) U) p i =
      stageAdjoint (diagram (B := B) (U.obj (level p))) p i ≫
        stageMap (canonicalMap (B := B) (U.map (GLCSimplexFaces.face p i))) (p+1) := by
  apply HomologicalComplex.hom_ext
  intro q
  let adj := ModuleCat.extendRestrictScalarsAdj (cofaceRing A B p i)
  change (adj.homEquiv _ _).symm ((stageFace (twist (B := B) U) p i).f q) =
    (adj.homEquiv _ _).symm ((stageFace (diagram (B := B) (U.obj (level p))) p i).f q) ≫
      (stageMap (canonicalMap (B := B) (U.map (GLCSimplexFaces.face p i))) (p+1)).f q
  rw [← adj.homEquiv_naturality_right_symm]
  apply congrArg (adj.homEquiv _ _).symm
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem twist_adjoint_quasiIso [Module.FaithfullyFlat A B] (p : ℕ) (i : Fin (p+2))
    [QuasiIso (U.map (GLCSimplexFaces.face p i))] :
    QuasiIso (stageAdjoint (twist (B := B) U) p i) := by
  rw [twist_adjoint]
  letI := adjoint_isIso (B := B) (U.obj (level p)) p i
  letI := canonical_stageMap_quasiIso (B := B) (U.map (GLCSimplexFaces.face p i)) (p+1)
  infer_instance

theorem twist_cartesian [Module.FaithfullyFlat A B]
    (h : ∀ ⦃i j : Faces⦄ (f : i ⟶ j), QuasiIso (U.map f)) :
    Cartesian (twist (B := B) U) := by
  constructor
  · intro p
    letI := h (GLCSimplexFaces.face p 0)
    exact twist_adjoint_quasiIso U p 0
  · letI := h (GLCSimplexFaces.face 0 1)
    exact twist_adjoint_quasiIso U 0 1

/-- A natural augmentation with pointwise quasi-isomorphisms to a constant
complex ensures all the structure maps are quasi-isomorphisms. -/
theorem constant_augmentation_maps {T : Complex A}
    (ε : U ⟶ (CategoryTheory.Functor.const Faces).obj T)
    (h : ∀ i, QuasiIso (ε.app i)) {i j : Faces} (f : i ⟶ j) :
    QuasiIso (U.map f) := by
  have hcomm := ε.naturality f
  change U.map f ≫ ε.app j = ε.app i ≫ 𝟙 T at hcomm
  have hcomm' := hcomm.trans (Category.comp_id (ε.app i))
  letI := h j
  exact (quasiIso_iff_comp_right (U.map f) (ε.app j)).mp (hcomm'.symm ▸ h i)

theorem coeffMap_id (T : Complex A) (p : ℕ) :
    coeffMap (B := B) (𝟙 T) p = 𝟙 _ :=
  ((tensorFunctor (scalarObj (A := A) (B := B) p)).mapHomologicalComplex (ComplexShape.up ℕ)).map_id T

theorem twistFace_const (T : Complex A) (p : ℕ) (i : Fin (p+2)) :
    twistFace (B := B) ((CategoryTheory.Functor.const Faces).obj T) p i =
      coface (B := B) T p i := by
  change coface (B := B) T p i ≫ coeffMap (B := B) (𝟙 T) (p+1) = _
  rw [coeffMap_id]
  exact Category.comp_id _

def augmentedTwist {T : Complex A}
    (ε : U ⟶ (CategoryTheory.Functor.const Faces).obj T) :
    Map (twist (B := B) U) (diagram (B := B) T) where
  comp p := coeffMap (B := B) (ε.app (level p)) p
  face_comm p i := by
    have h := (twistMap (B := B) ε).face_comm p i
    change twistFace (B := B) U p i ≫ coeffMap (B := B) (ε.app (level (p+1))) (p+1) =
      coeffMap (B := B) (ε.app (level p)) p ≫
        twistFace (B := B) ((CategoryTheory.Functor.const Faces).obj T) p i at h
    rw [twistFace_const] at h
    exact h
  action_comm p a := (twistMap (B := B) ε).action_comm p a

theorem augmentedTwist_stage {T : Complex A}
    (ε : U ⟶ (CategoryTheory.Functor.const Faces).obj T) (p : ℕ) :
    stageMap (augmentedTwist (B := B) U ε) p =
      stageMap (canonicalMap (B := B) (ε.app (level p))) p := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem augmentedTwist_quasiIso [Module.FaithfullyFlat A B] {T : Complex A}
    (ε : U ⟶ (CategoryTheory.Functor.const Faces).obj T)
    (h : ∀ i, QuasiIso (ε.app i)) (p : ℕ) :
    QuasiIso (stageMap (augmentedTwist (B := B) U ε) p) := by
  rw [augmentedTwist_stage]
  letI := h (level p)
  exact canonical_stageMap_quasiIso (B := B) (ε.app (level p)) p

end
end GLCFaceStageCartesian
