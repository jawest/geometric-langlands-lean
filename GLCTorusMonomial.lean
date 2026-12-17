import GLCTorusFrame
import GLCTorusProduct

/-! # Monomial pullback of invariant one-forms

A homomorphism of integral character lattices acts on the group rings.
Pullback of the universal differential intertwines the invariant inclusion
with the contravariant tangent matrix on logarithmic increments.
-/

open KaehlerDifferential GLCTorusAtlas GLC1.ProjectiveLine.Forms
set_option warningAsError true
set_option maxHeartbeats 600000

namespace GLCTorusFrame
noncomputable section
universe u
variable (k : Type u) [Field k] {m n r : ℕ}

def monomial (f : W m →+ W n) : R k m →ₐ[k] R k n :=
  AddMonoidAlgebra.mapDomainAlgHom k k f

theorem monomial_χ (f : W m →+ W n) (w : W m) :
    monomial k f (χ k w) = χ k (f w) := Finsupp.mapDomain_single

theorem monomial_comp (f : W m →+ W n) (g : W n →+ W r) :
    monomial k (g.comp f) = (monomial k g).comp (monomial k f) :=
  AddMonoidAlgebra.mapDomainAlgHom_comp k k f g

theorem pull_log (f : W m →+ W n) (w : W m) :
    pullForm k (monomial k f) (logWeight k w) = logWeight k (f w) := by
  rw [logWeight_apply, pullForm_smul, pullForm_D, monomial_χ, monomial_χ, map_neg]
  rfl

/-- The full pullback matrix, including nonconstant coefficients. -/
theorem pull_coords (f : W m →+ W n) (ω : Ω[R k m⁄k]) (j : Fin n) :
    coords k (pullForm k (monomial k f) ω) j =
      ∑ i, monomial k f (coords k ω i) * (f (axis i) j : R k n) := by
  conv_lhs => rw [expand k ω]
  simp only [map_sum, pullForm_smul, pull_log, map_smul, Finset.sum_apply, Pi.smul_apply,
    coords_log, smul_eq_mul]

def embed : Form k n 1 →ₗ[k] Ω[R k n⁄k] where
  toFun ω := ∑ i, readOne ω (Pi.basisFun k (Fin n) i) • logWeight k (axis i)
  map_add' _ _ := by simp [readOne, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [readOne, Finset.smul_sum, smul_smul]

theorem embed_apply (ω : Form k n 1) :
    embed k ω = ∑ i, readOne ω (Pi.basisFun k (Fin n) i) • logWeight k (axis i) := rfl

theorem coords_embed (ω : Form k n 1) (i : Fin n) :
    coords k (embed k ω) i = algebraMap k (R k n) (readOne ω (Pi.basisFun k (Fin n) i)) := by
  rw [embed_apply, map_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [LinearMap.map_smul_of_tower, Pi.smul_apply, coords_log]
    simp [axis, Algebra.smul_def]
  · intro j _ hj
    rw [LinearMap.map_smul_of_tower, Pi.smul_apply, coords_log]
    simp [axis, Pi.single_eq_of_ne (Ne.symm hj)]
  · simp

theorem embed_injective : Function.Injective (embed k (n := n)) := by
  intro ω η h
  apply (AlternatingMap.ofSubsingleton k (V k n) k (0 : Fin 1)).symm.injective
  apply (Pi.basisFun k (Fin n)).ext
  intro i
  have e := congrArg (fun a => coords k a i) h
  dsimp only at e
  rw [coords_embed, coords_embed] at e
  exact (algebraMap k (R k n)).injective e

def matrixTangent (f : W m →+ W n) : V k n →ₗ[k] V k m where
  toFun v i := ∑ j, (f (axis i) j : k) * v j
  map_add' _ _ := by funext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by funext i; simp [Finset.mul_sum, mul_left_comm]

theorem matrix_axis (f : W m →+ W n) (i : Fin m) (j : Fin n) :
    matrixTangent k f (Pi.basisFun k (Fin n) j) i = (f (axis i) j : k) := by
  simp [matrixTangent, Pi.basisFun_apply, Pi.single_apply]

theorem read_expand (ω : Form k n 1) (v : V k n) :
    readOne ω v = ∑ i, v i * readOne ω (Pi.basisFun k (Fin n) i) := by
  let l := (AlternatingMap.ofSubsingleton k (V k n) k (0 : Fin 1)).symm ω
  change l v = ∑ i, v i * l (Pi.basisFun k (Fin n) i)
  conv_lhs => rw [← (Pi.basisFun k (Fin n)).sum_repr v]
  simp only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul]

theorem embed_natural (f : W m →+ W n) (ω : Form k m 1) :
    pullForm k (monomial k f) (embed k ω) = embed k (ω.compLinearMap (matrixTangent k f)) := by
  apply (frame k).injective
  change coords k _ = coords k _
  funext j
  rw [pull_coords, coords_embed]
  change _ = algebraMap k (R k n) (readOne ω (matrixTangent k f (Pi.basisFun k (Fin n) j)))
  rw [read_expand, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [matrix_axis, coords_embed, AlgHom.commutes, map_mul, map_intCast, mul_comm]

theorem matrix_comp (f : W m →+ W n) (g : W n →+ W r) :
    matrixTangent k (g.comp f) = (matrixTangent k f).comp (matrixTangent k g) := by
  apply (Pi.basisFun k (Fin r)).ext
  intro j
  funext i
  rw [matrix_axis, AddMonoidHom.comp_apply, LinearMap.comp_apply]
  conv_lhs => rw [← decompose (f (axis i)), map_sum, Finset.sum_apply]
  change _ = ∑ l, (f (axis i) l : k) * matrixTangent k g (Pi.basisFun k (Fin r) j) l
  simp only [map_zsmul, Pi.smul_apply]
  simp only [matrix_axis, zsmul_eq_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_id]

theorem matrix_faithful [CharZero k] (f g : W m →+ W n)
    (h : matrixTangent k f = matrixTangent k g) : f = g := by
  have eq : ∀ i, f (axis i) = g (axis i) := by
    intro i
    funext j
    apply Int.cast_injective (α := k)
    rw [← matrix_axis, ← matrix_axis, h]
  apply AddMonoidHom.ext
  intro w
  rw [← decompose w]
  simp only [map_sum, map_zsmul, eq]

end
end GLCTorusFrame
