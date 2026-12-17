import GLCTorusMonomial
import GLCTorusLaurent

/-! # The integral edge maps of the torus nerve

Pulling a character along a simplex map sums the weights of the
image intervals. This realizes the existing invariant pullback on
actual Kähler one-forms, including the empty product.
-/

open CategoryTheory SimplexCategory GLCTorusAtlas GLC1.ProjectiveLine.Forms
set_option warningAsError true
set_option maxHeartbeats 600000

namespace GLCTorusFrame
noncomputable section
universe u
variable {a b c : SimplexCategory} {n : ℕ}

def edge (f : a ⟶ b) (i : Fin a.len) : W b.len := fun j =>
  (if j.val < (f.toOrderHom i.succ).val then 1 else 0) -
  (if j.val < (f.toOrderHom i.castSucc).val then 1 else 0)

def weights (f : a ⟶ b) : W a.len →+ W b.len where
  toFun w := ∑ i, w i • edge f i
  map_zero' := by simp
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]

theorem weights_axis (f : a ⟶ b) (i : Fin a.len) : weights f (axis i) = edge f i := by
  simp [weights, axis, Pi.single_apply, ite_smul]

variable (k : Type u) [Field k]

theorem potential_axis (j : Fin n) (l : Fin (n+1)) :
    potential (Pi.basisFun k (Fin n) j) l = if j.val < l.val then 1 else 0 := by
  rw [potential, Finset.sum_eq_single j]
  · simp [Pi.basisFun_apply]
  · intro i _ hi
    simp [Pi.basisFun_apply, Pi.single_eq_of_ne hi]
  · simp

theorem edge_tangent (f : a ⟶ b) : matrixTangent k (weights f) = tangent k f := by
  apply (Pi.basisFun k (Fin b.len)).ext
  intro j
  funext i
  rw [matrix_axis, weights_axis]
  change _ = potential (Pi.basisFun k (Fin b.len) j) (f.toOrderHom i.succ) -
    potential (Pi.basisFun k (Fin b.len) j) (f.toOrderHom i.castSucc)
  rw [potential_axis, potential_axis]
  simp [edge]

theorem weights_comp (f : a ⟶ b) (g : b ⟶ c) :
    weights (f ≫ g) = (weights g).comp (weights f) := by
  apply matrix_faithful ℚ
  rw [matrix_comp, edge_tangent, edge_tangent, edge_tangent]
  exact LinearMap.ext (tangent_comp f g)

theorem weights_id (a : SimplexCategory) : weights (𝟙 a) = AddMonoidHom.id _ := by
  apply matrix_faithful ℚ
  rw [edge_tangent]
  apply (Pi.basisFun ℚ (Fin a.len)).ext
  intro j
  funext i
  rw [matrix_axis, tangent_id]
  simp [axis, Pi.basisFun_apply, Pi.single_apply, eq_comm]

theorem ring_comp (f : a ⟶ b) (g : b ⟶ c) :
    monomial k (weights (f ≫ g)) =
      (monomial k (weights g)).comp (monomial k (weights f)) := by
  rw [weights_comp, monomial_comp]

theorem ring_id (a : SimplexCategory) : monomial k (weights (𝟙 a)) = AlgHom.id k _ := by
  apply AddMonoidAlgebra.algHom_ext
  intro w
  change monomial k _ (χ k w) = χ k w
  rw [monomial_χ, weights_id]
  rfl

theorem atlas_natural (f : a ⟶ b) (ω : Form k a.len 1) :
    pullForm k (monomial k (weights f)) (embed k ω) = embed k (pull k 1 f ω) := by
  rw [embed_natural, edge_tangent]
  rfl

theorem pull_faces_comp (f : a ⟶ b) (g : b ⟶ c) (ω : Ω[R k a.len⁄k]) :
    pullForm k (monomial k (weights (f ≫ g))) ω =
      pullForm k (monomial k (weights g)) (pullForm k (monomial k (weights f)) ω) := by
  rw [expand k ω, weights_comp]
  simp only [map_sum, pullForm_smul, pull_log]
  simp only [monomial_comp, AlgHom.comp_apply,
    AddMonoidHom.comp_apply]

theorem pull_faces_id (ω : Ω[R k a.len⁄k]) :
    pullForm k (monomial k (weights (𝟙 a))) ω = ω := by
  rw [expand k ω]
  simp only [map_sum, pullForm_smul, pull_log]
  simp only [ring_id, AlgHom.id_apply]
  simp only [weights_id,
    AddMonoidHom.id_apply]

def kaehlerRow : CosimplicialObject (ModuleCat.{u} k) where
  obj a := ModuleCat.of k (Ω[R k a.len⁄k])
  map f := ModuleCat.ofHom (pullForm k (monomial k (weights f)))
  map_id a := ModuleCat.hom_ext (LinearMap.ext fun ω => pull_faces_id k (a := a) ω)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext (pull_faces_comp k f g))

def inclusion : invariantRows k 1 ⟶ kaehlerRow k where
  app _ := ModuleCat.ofHom (embed k)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun ω => (atlas_natural k f ω).symm)

theorem inclusion_mono : Mono (inclusion k) where
  right_cancellation {Z} f g h := by
    apply NatTrans.ext
    funext a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply embed_injective k
    exact congrArg (fun t : Z ⟶ kaehlerRow k => (t.app a).hom x) h

theorem projection_before (i : Fin (n+2)) (j : Fin n) (h : j.val + 1 < i.val) :
    monomial k (weights (δ i)) (χ k (axis j)) = χ k (axis j.castSucc) := by
  rw [monomial_χ]
  congr 1
  funext l
  apply Int.cast_injective (α := ℚ)
  rw [← matrix_axis, edge_tangent, face_before _ _ _ h]
  simp [axis, Pi.basisFun_apply, Pi.single_apply, eq_comm]

theorem projection_after (i : Fin (n+2)) (j : Fin n) (h : i.val ≤ j.val) :
    monomial k (weights (δ i)) (χ k (axis j)) = χ k (axis j.succ) := by
  rw [monomial_χ]
  congr 1
  funext l
  apply Int.cast_injective (α := ℚ)
  rw [← matrix_axis, edge_tangent, face_after _ _ _ h]
  simp [axis, Pi.basisFun_apply, Pi.single_apply, eq_comm]

theorem unit_other (i : Fin (n+1)) (j : Fin n) :
    monomial k (weights (σ i)) (χ k (axis (i.succAbove j))) = χ k (axis j) := by
  rw [monomial_χ]
  congr 1
  funext l
  apply Int.cast_injective (α := ℚ)
  rw [← matrix_axis, edge_tangent, insert_other]
  simp [axis, Pi.basisFun_apply, Pi.single_apply, eq_comm]

theorem unit_coordinate (i : Fin (n+1)) :
    monomial k (weights (σ i)) (χ k (axis i)) = 1 := by
  have e : weights (σ i) (axis i) = 0 := by
    funext j
    apply Int.cast_injective (α := ℚ)
    rw [← matrix_axis, edge_tangent, insert_zero]
    simp
  rw [monomial_χ, e, χ_zero]

theorem multiply_coordinate (i : Fin n) :
    monomial k (weights (δ i.succ.castSucc)) (χ k (axis i)) =
      χ k (axis i.castSucc) * χ k (axis i.succ) := by
  rw [monomial_χ, ← χ_add]
  congr 1
  funext j
  apply Int.cast_injective (α := ℚ)
  rw [← matrix_axis, edge_tangent, face_multiply]
  simp [axis, Pi.basisFun_apply, Pi.single_apply, eq_comm]

def pairWeights : W 2 ≃+ ℤ × ℤ where
  toFun w := (w 0, w 1)
  invFun w := ![w.1,w.2]
  left_inv w := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def pairIso : R k 2 ≃ₐ[k] GLCLaurentProduct.R k :=
  AddMonoidAlgebra.domCongr k k pairWeights

theorem pair_log (w : W 2) :
    pullForm k (pairIso k).toAlgHom (logWeight k w) =
      GLCLaurentProduct.logWeight k (pairWeights w) := by
  have eq (v : W 2) : (pairIso k).toAlgHom (χ k v) =
      GLCLaurentProduct.χ k (pairWeights v) :=
    AddMonoidAlgebra.domCongr_single k k pairWeights v 1
  rw [logWeight_apply, pullForm_smul, pullForm_D, eq, eq, map_neg]
  rfl

theorem pair_compare (ω : Form k 2 1) :
    pullForm k (pairIso k).toAlgHom (embed k ω) = pairForm ω := by
  rw [embed_apply, Fin.sum_univ_two, map_add, map_smul, map_smul, pair_log, pair_log]
  rw [show pairWeights (axis 0) = (1, 0) by decide, show pairWeights (axis 1) = (0, 1) by decide]
  rfl

end
end GLCTorusFrame
