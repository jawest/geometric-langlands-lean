import GLCAmitsurCanonicalFunctor
import GLCAmitsurPowerMaps
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-! The strict canonical diagram extends to all simplex maps,
and its horizontal complex is Mathlib's alternating coface complex. -/
open CategoryTheory Simplicial
open scoped BigOperators
namespace GLCAmitsurCanonicalCosimplicial
open GLCAmitsurCanonicalDiagram GLCAmitsurCofaceAlgebra GLCAmitsurPowerMaps
  GLCAmitsurCohomologyRows
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (X : Complex A)

/-- The full ordinary cosimplicial object of complexes. -/
def canonical : CosimplicialObject (Complex A) where
  obj Δ := obj (B := B) X Δ.len
  map {Δ Θ} f := tensoredMap (p := Δ.len) (r := Θ.len) X
    (mapSlots A B (Θ.len+1) (Δ.len+1) f.toOrderHom).toLinearMap
  map_id Δ := by
    change tensoredMap (p := Δ.len) (r := Δ.len) X
      (mapSlots A B (Δ.len+1) (Δ.len+1) id).toLinearMap = _
    rw [mapSlots_id]
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b x
    rfl
  map_comp {Δ Θ Ω} f g := by
    change tensoredMap (p := Δ.len) (r := Ω.len) X
      (mapSlots A B (Ω.len+1) (Δ.len+1) (g.toOrderHom ∘ f.toOrderHom)).toLinearMap =
        tensoredMap (p := Δ.len) (r := Θ.len) X
          (mapSlots A B (Θ.len+1) (Δ.len+1) f.toOrderHom).toLinearMap ≫
        tensoredMap (p := Θ.len) (r := Ω.len) X
          (mapSlots A B (Ω.len+1) (Θ.len+1) g.toOrderHom).toLinearMap
    rw [tensoredMap_comp, ← mapSlots_comp]
    rfl

theorem canonical_face (p : ℕ) (i : Fin (p+2)) :
    (canonical (B := B) X).map (SimplexCategory.δ i) = coface (B := B) X p i := by
  change tensoredMap (p := p) (r := p+1) X (mapSlots A B (p+2) (p+1) i.succAbove).toLinearMap = _
  rw [mapSlots_face]
  rfl

theorem canonical_degeneracy (p : ℕ) (i : Fin (p+1)) :
    (canonical (B := B) X).map (SimplexCategory.σ i) =
      tensoredMap (p := p+1) (r := p) X (GLCAmitsurCodegeneracy.degeneracy A B p i).toLinearMap := by
  change tensoredMap (p := p+1) (r := p) X (mapSlots A B (p+1) (p+2) i.predAbove).toLinearMap = _
  rw [mapSlots_merge]

/-- The actual integer-signed alternating differential agrees with the
base-ring-signed differential already used for total descent. -/
theorem alternating_read (p : ℕ) :
    AlgebraicTopology.AlternatingCofaceMapComplex.objD (canonical (B := B) X) p =
      differential (diagram (B := B) X) p := by
  unfold AlgebraicTopology.AlternatingCofaceMapComplex.objD differential
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change (-1 : ℤ)^i.val • (canonical (B := B) X).map (SimplexCategory.δ i) =
    (-1 : A)^i.val • coface (B := B) X p i
  rw [canonical_face, ← Int.cast_smul_eq_zsmul A, Int.cast_pow, Int.cast_neg, Int.cast_one]


end
end GLCAmitsurCanonicalCosimplicial
