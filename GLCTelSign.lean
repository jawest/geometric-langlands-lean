import GLCTelNerve

/-! Normalizing the mixed triangle kills the constant summand and leaves the negative degree-shifted inclusion. -/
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

open ConeRotation CochainComplex.HomComplex
theorem normalized (j : ℕ) :
    (simplexRead k (F j) (telescope f) 1).hom (actualTrack f j) =
      - ((Cochain.ofHom (inc F j)).comp (mappingCone.inl (diff f)) (zero_add _)) := by
  have e : (pre (inc F j) _).app (op ⦋1⦌) (ConeTrack.conePath k (diff f)) =
      Three.pre (inc F j) (ConeTrack.conePath k (diff f)) :=
    (congrFun (NatTrans.congr_app (ConeTrack.precomposition k (telescope f) (inc F j)) _)
      (ConeTrack.conePath k (diff f))).symm
  rw [track_formula,e]
  let read := (simplexRead k (F j) (telescope f) 1).hom
  change read ((show el (F j) (telescope f) (op ⦋1⦌) from constant (legMap f j)) -
    (show el (F j) (telescope f) (op ⦋1⦌) from Three.pre (inc F j) (ConeTrack.conePath k (diff f)))) = _
  rw [map_sub,← constant_degen]
  have z : read ((sHom (F j) (telescope f)).σ 0 (homEquiv' _ _ (legMap f j))) = 0 :=
    simplexRead_degenerate k _ _ (n := 0) 0 _
  rw [z,zero_sub]
  exact congrArg Neg.neg ((pre_read k (inc F j) (ConeTrack.conePath k (diff f))).trans
    (congrArg (fun z => (Cochain.ofHom (inc F j)).comp z (zero_add _))
      (ConeTrack.conePath_read k (diff f))))

theorem normalized_component (j : ℕ) (i : ℤ) :
    ((simplexRead k (F j) (telescope f) 1).hom (actualTrack f j)).v i (i-1) (by omega) ≫
      (mappingCone.fst (diff f)).1.v (i-1) i (by omega) = -(inc F j).f i := by
  rw [normalized,Cochain.neg_v,Preadditive.neg_comp,Cochain.comp_v _ _ _ i i (i-1)
    (by omega) (by omega),Cochain.ofHom_v,Category.assoc,mappingCone.inl_v_fst_v,
    Category.comp_id]

end GLCFoundations.FieldStages.Weights.Telescope
