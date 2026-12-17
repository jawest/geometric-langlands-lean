import GLCTorusSigned
import GLCAlexanderWhitneyTensor

/-! # The two simplicial cuts on actual Laurent forms -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCTorusAW
noncomputable section
universe u
open GLCTorusFrame GLCTorusTotal GLCFoundations
variable (k : Type u) [Field k] {m n p q r s t : ℕ}

abbrev U := full (deRhamNerve k)
abbrev L := normalized (deRhamNerve k)

def act (f : ⦋p⦌ ⟶ ⦋r⦌) : Actual k p →ₐ[k] Actual k r :=
  actualPull k (weights f)

theorem act_comp (f : ⦋p⦌ ⟶ ⦋r⦌) (g : ⦋r⦌ ⟶ ⦋t⦌) (x : Actual k p) :
    act k g (act k f x) = act k (f ≫ g) x := by
  unfold act
  rw [weights_comp, actualPull_comp]

def block (h : p+r=n) (x : Actual k p) (y : Actual k r) : Actual k n :=
  act k (AlexanderWhitney.front h) x * act k (AlexanderWhitney.back h) y

def faces (x : Actual k p) : Actual k (p+1) :=
  ∑ i : Fin (p+2), (-1:ℤ)^i.val • act k (SimplexCategory.δ i) x

theorem faces_block (h : p+r=n) (x : Actual k p) (y : Actual k r) :
    faces k (block k h x y) =
      block k (AlexanderWhitney.left h) (faces k x) y +
      (-1:ℤ)^p • block k (AlexanderWhitney.right h) x (faces k y) := by
  unfold block faces
  simp only [map_sum, map_zsmul, map_mul, act_comp, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul, ← pow_add]
  exact AlexanderWhitney.alternating_faces h (fun f g => act k f x * act k g y)

theorem forms_block (h : p+r=n) (x : Piece k p q) (y : Piece k r s) :
    exteriorD k (block k h x.val y.val) =
      block k h (exteriorD k x.val) y.val +
      (-1:ℤ)^q • block k h x.val (exteriorD k y.val) := by
  unfold block act
  rw [exteriorD_leibniz k (actualPull_degree k _ x.property), exteriorD_pull, exteriorD_pull,
    ← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one]

def Hdiff (x : Piece k p q) : Piece k (p+1) q :=
  (((U k).d p (p+1)).f q).hom x

theorem Hdiff_val (x : Piece k p q) : (Hdiff k x).val = faces k x.val := by
  let F : ((deRhamNerve k).obj ⦋p⦌ ⟶ (deRhamNerve k).obj ⦋p+1⦌) →+ Actual k (p+1) :=
    { toFun := fun f => ((f.f q).hom x).val
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have e : (U k).d p (p+1) = AlternatingCofaceMapComplex.objD (deRhamNerve k) p :=
    CochainComplex.of_d _ _ (AlternatingCofaceMapComplex.d_squared (deRhamNerve k)) p
  change F ((U k).d p (p+1)) = _
  rw [e, AlternatingCofaceMapComplex.objD, map_sum]
  simp only [map_zsmul]
  rfl

def Vdiff (x : Piece k p q) : Piece k p (q+1) :=
  (-1:ℤ)^p • partialD k p q x

theorem Vdiff_val (x : Piece k p q) :
    (Vdiff k x).val = (-1:ℤ)^p • exteriorD k x.val := rfl

end
end GLCTorusAW
