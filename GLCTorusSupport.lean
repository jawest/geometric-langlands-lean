import GLCTorusComparison
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! # Support of normalized invariant exterior powers

Deleting a coordinate and reinserting zero fixes a basis monomial
missing that coordinate. Successively subtract these projections.
On the common kernel this is the identity, but on every lower degree
basis wedge one of the steps gives zero.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLCTorusTotal
noncomputable section
universe u
open GLCTorusFrame GLCTorusAtlas
variable (k : Type u) [Field k] {n p q : ℕ}

theorem constant_wedge {m : ℕ} (f : W m →+ W n) (v : Fin q → V k m) :
    constantPull k f q (exteriorPower.ιMulti k q v) =
      exteriorPower.ιMulti k q (cotangent k f ∘ v) :=
  Subtype.ext (ExteriorAlgebra.map_apply_ιMulti _ v)

theorem high_zero (h : n < q) (x : InvPiece k n q) : x = 0 := by
  have e : (LinearMap.id : InvPiece k n q →ₗ[k] InvPiece k n q) = 0 := by
    apply exteriorPower.linearMap_ext
    apply Basis.ext_alternating (Pi.basisFun k (Fin n))
    intro v hv
    have a := Fintype.card_le_of_injective v hv
    simp only [Fintype.card_fin] at a
    omega
  exact DFunLike.congr_fun e x

def deleteMap (i : Fin (n+1)) := weights (SimplexCategory.σ i)

def wipe (i : Fin (n+1)) : V k (n+1) →ₗ[k] V k (n+1) :=
  (tangent k (SimplexCategory.σ i)).comp (cotangent k (deleteMap i))

theorem wipe_self (i : Fin (n+1)) : wipe k i (Pi.basisFun k _ i) = 0 := by
  erw [wipe, LinearMap.comp_apply, ← symbol_axis, cotangent_symbol]
  have e : symbol k (deleteMap i (axis i)) = 0 := by
    funext j
    change (deleteMap i (axis i) j : k) = 0
    rw [← matrix_axis, deleteMap, edge_tangent, insert_zero]
  erw [e, map_zero]

theorem wipe_other (i j : Fin (n+1)) (h : j ≠ i) :
    wipe k i (Pi.basisFun k _ j) = Pi.basisFun k _ j := by
  induction j using Fin.succAboveCases i
  · contradiction
  · rename_i j
    erw [wipe, LinearMap.comp_apply, ← symbol_axis, cotangent_symbol]
    have e : symbol k (deleteMap i (axis (i.succAbove j))) = Pi.basisFun k (Fin n) j := by
      funext l
      change (deleteMap i (axis (i.succAbove j)) l : k) = _
      rw [← matrix_axis, deleteMap, edge_tangent, insert_other]
      simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
    erw [e, insert_basis, symbol_axis]

def remove (q : ℕ) (i : Fin (n+1)) : InvPiece k (n+1) q →ₗ[k] InvPiece k (n+1) q :=
  LinearMap.id - (exteriorPower.map q (tangent k (SimplexCategory.σ i))).comp
    (constantPull k (deleteMap i) q)

def sweep (q : ℕ) : List (Fin (n+1)) → InvPiece k (n+1) q →ₗ[k] InvPiece k (n+1) q
  | [] => LinearMap.id
  | i :: l => (sweep q l).comp (remove k q i)

theorem sweep_fixed (x : InvPiece k (n+1) q)
    (h : ∀ i : Fin (n+1), constantPull k (deleteMap i) q x = 0) (l : List (Fin (n+1))) :
    sweep k q l x = x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [sweep, LinearMap.comp_apply, remove, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, h, map_zero, sub_zero, ih]

theorem sweep_basis (v : Fin q → Fin (n+1)) (l : List (Fin (n+1)))
    (h : ∃ i ∈ l, i ∉ Set.range v) :
    sweep k q l (exteriorPower.ιMulti k q (Pi.basisFun k _ ∘ v)) = 0 := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    rw [sweep, LinearMap.comp_apply, remove, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply]
    erw [constant_wedge k (deleteMap i) (Pi.basisFun k _ ∘ v), exteriorPower.map_apply_ιMulti]
    by_cases hi : i ∈ Set.range v
    · have e : exteriorPower.ιMulti k q (tangent k (SimplexCategory.σ i) ∘
          cotangent k (deleteMap i) ∘ Pi.basisFun k _ ∘ v) = 0 := by
        obtain ⟨j, hj⟩ := hi
        apply AlternatingMap.map_coord_zero _ j
        change wipe k i (Pi.basisFun k _ (v j)) = 0
        rw [hj, wipe_self]
      rw [e, sub_zero]
      apply ih
      obtain ⟨j,hj,hv⟩ := h
      exact ⟨j, (List.mem_cons.mp hj).resolve_left (by rintro rfl; contradiction), hv⟩
    · have e : tangent k (SimplexCategory.σ i) ∘ cotangent k (deleteMap i) ∘
          Pi.basisFun k _ ∘ v = Pi.basisFun k _ ∘ v := by
        funext j
        exact wipe_other k i (v j) (fun h => hi ⟨j, h⟩)
      erw [e, sub_self, map_zero]

theorem low_zero (hq : q < n+1) (x : InvPiece k (n+1) q)
    (h : ∀ i : Fin (n+1), constantPull k (deleteMap i) q x = 0) : x = 0 := by
  have e : sweep k q (List.finRange (n+1)) = 0 := by
    apply exteriorPower.linearMap_ext
    apply Basis.ext_alternating (Pi.basisFun k (Fin (n+1)))
    intro v _
    apply sweep_basis
    by_contra! hall
    have hsurj : Function.Surjective v := fun i => hall i (by simp)
    have a := Fintype.card_le_of_surjective v hsurj
    simp only [Fintype.card_fin] at a
    omega
  rw [← sweep_fixed k x h (List.finRange (n+1)), e, LinearMap.zero_apply]

end
end GLCTorusTotal
