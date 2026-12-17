import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Determinant

/-!
# Invariant forms in the multiplicative nerve

At arity n use alternating p-covectors on kⁿ, the exterior forms on the
coordinate span. A tangent vector assigns logarithmic increments to edges.
Sum the increments to a potential on vertices, pull back that potential,
then take differences. Constants disappear, giving strict functoriality.
-/

set_option warningAsError true
open CategoryTheory SimplexCategory
namespace GLCTorusAtlas
noncomputable section

universe u
variable {k : Type u} [Field k] {n m p : ℕ}

abbrev V (k : Type u) (n : ℕ) := Fin n → k
abbrev Form (k : Type u) [Field k] (n p : ℕ) := AlternatingMap k (V k n) k (Fin p)

def potential (v : V k n) (j : Fin (n+1)) : k :=
  ∑ i : Fin n, if i.val < j.val then v i else 0

theorem step (v : V k n) (i : Fin n) :
    potential v i.succ - potential v i.castSucc = v i := by
  rw [potential, potential, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    have hn : j.val ≠ i.val := mt Fin.ext h
    simp only [Fin.val_succ, Fin.coe_castSucc]
    split_ifs <;> first | exact sub_self _ | omega
  · simp

/-- Interval sums along the image edges of a monotone map. -/
def tangent (k : Type u) [Field k] {a b : SimplexCategory} (f : a ⟶ b) :
    V k b.len →ₗ[k] V k a.len where
  toFun v i := potential v (f.toOrderHom i.succ) - potential v (f.toOrderHom i.castSucc)
  map_add' v w := by
    funext i
    simp only [potential, Pi.add_apply, ite_add_zero, ← ite_zero_add, Finset.sum_add_distrib]
    abel
  map_smul' c v := by
    funext i
    simp only [potential, Pi.smul_apply, RingHom.id_apply, smul_sub, Finset.smul_sum,
      smul_ite, smul_zero]

theorem potential_tangent {a b : SimplexCategory} (f : a ⟶ b) (v : V k b.len)
    (j : Fin (a.len+1)) : potential (tangent k f v) j =
      potential v (f.toOrderHom j) - potential v (f.toOrderHom 0) := by
  induction j using Fin.induction with
  | zero => simp [potential]
  | succ i ih =>
    have e := step (tangent k f v) i
    rw [ih] at e
    change _ = potential v (f.toOrderHom i.succ) - potential v (f.toOrderHom i.castSucc) at e
    rw [sub_eq_iff_eq_add.mp e]
    abel

theorem tangent_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) (v : V k c.len) :
    tangent k (f ≫ g) v = tangent k f (tangent k g v) := by
  funext i
  change potential v (g.toOrderHom (f.toOrderHom i.succ)) -
      potential v (g.toOrderHom (f.toOrderHom i.castSucc)) =
    potential (tangent k g v) (f.toOrderHom i.succ) -
      potential (tangent k g v) (f.toOrderHom i.castSucc)
  rw [potential_tangent, potential_tangent, sub_sub_sub_cancel_right]

theorem tangent_id (a : SimplexCategory) (v : V k a.len) : tangent k (𝟙 a) v = v :=
  funext (step v)

def pull (k : Type u) [Field k] (p : ℕ) {a b : SimplexCategory} (f : a ⟶ b) :
    Form k a.len p →ₗ[k] Form k b.len p where
  toFun ω := ω.compLinearMap (tangent k f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_apply {a b : SimplexCategory} (f : a ⟶ b) (ω : Form k a.len p)
    (v : Fin p → V k b.len) : pull k p f ω v = ω (fun i => tangent k f (v i)) := rfl

theorem pull_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) (ω : Form k a.len p) :
    pull k p (f ≫ g) ω = pull k p g (pull k p f ω) := by
  ext v
  simp only [pull_apply, tangent_comp]

theorem pull_id {a : SimplexCategory} (ω : Form k a.len p) : pull k p (𝟙 a) ω = ω := by
  ext v
  simp only [pull_apply, tangent_id]

def invariantRows (k : Type u) [Field k] (p : ℕ) : CosimplicialObject (ModuleCat.{u} k) where
  obj a := ModuleCat.of k (Form k a.len p)
  map f := ModuleCat.ofHom (pull k p f)
  map_id a := ModuleCat.hom_ext (LinearMap.ext fun ω => pull_id (a := a) ω)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun ω => pull_comp f g ω)

/-- Unit insertion has zero logarithmic increment at the inserted edge. -/
theorem insert_zero (i : Fin (n+1)) (v : V k n) : tangent k (σ i) v i = 0 := by
  change potential v (i.predAbove i.succ) - potential v (i.predAbove i.castSucc) = 0
  rw [Fin.predAbove_succ_self, Fin.predAbove_castSucc_self, sub_self]

theorem insert_other (i : Fin (n+1)) (v : V k n) (j : Fin n) :
    tangent k (σ i) v (i.succAbove j) = v j := by
  change potential v (i.predAbove (i.succAbove j).succ) -
      potential v (i.predAbove (i.succAbove j).castSucc) = _
  rcases lt_or_ge j.castSucc i with h|h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_succ_of_lt _ _ h,
      Fin.predAbove_castSucc_of_le _ _ h.le]
    exact step v j
  · have hj : i < j.succ := Fin.le_castSucc_iff.mp h
    rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_succ_of_le _ _ hj.le,
      Fin.predAbove_castSucc_of_lt _ _ hj]
    exact step v j

/-- Before the omitted vertex the face retains the original edge. -/
theorem face_before (i : Fin (n+2)) (v : V k (n+1)) (j : Fin n)
    (h : j.val + 1 < i.val) : tangent k (δ i) v j = v j.castSucc := by
  change potential v (i.succAbove j.succ) - potential v (i.succAbove j.castSucc) = _
  rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt _ _ (by change j.val < i.val; omega)]
  exact step v j.castSucc

/-- After it, the face shifts the edge index by one. -/
theorem face_after (i : Fin (n+2)) (v : V k (n+1)) (j : Fin n)
    (h : i.val ≤ j.val) : tangent k (δ i) v j = v j.succ := by
  change potential v (i.succAbove j.succ) - potential v (i.succAbove j.castSucc) = _
  rw [Fin.succAbove_of_le_castSucc _ _ (by change i.val ≤ j.val + 1; omega), Fin.succAbove_of_le_castSucc _ _ h]
  exact step v j.succ

/-- At an inner face, the two adjacent logarithmic increments add. -/
theorem face_multiply (v : V k (n+1)) (j : Fin n) :
    tangent k (δ j.succ.castSucc) v j = v j.castSucc + v j.succ := by
  change potential v (j.succ.castSucc.succAbove j.succ) -
      potential v (j.succ.castSucc.succAbove j.castSucc) = _
  rw [Fin.succAbove_of_le_castSucc _ _ le_rfl, Fin.succAbove_of_castSucc_lt _ _ (Nat.lt_succ_self j.val),
    ← step v j.castSucc, ← step v j.succ, show j.castSucc.succ = j.succ.castSucc by rfl]
  abel

end
end GLCTorusAtlas
