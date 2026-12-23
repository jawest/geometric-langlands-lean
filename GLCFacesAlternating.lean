/-
The signed double-sum cancellation proof is adapted from Mathlib's
AlgebraicTopology/AlternatingFaceMapComplex.lean (copyright 2021 Joël Riou;
authors Joël Riou, Adam Topaz, Johan Commelin), Apache 2.0.
-/
import GLCSimplexFaces
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

open CategoryTheory CategoryTheory.Preadditive Opposite
open scoped BigOperators
namespace GLCFacesAlternating
open GLCSimplexFaces
universe u v
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (X : Facesᵒᵖ ⥤ C)

def faceMap (n : ℕ) (i : Fin (n+2)) : X.obj (op (level (n+1))) ⟶ X.obj (op (level n)) :=
  X.map (face n i).op

omit [Preadditive C] in
theorem faceMap_comm {n : ℕ} {i : Fin (n+3)} {j : Fin (n+2)} (H : i ≤ Fin.castSucc j) :
    faceMap X (n+1) j.succ ≫ faceMap X n
      (i.castLT (Nat.lt_of_le_of_lt (Fin.le_iff_val_le_val.mp H) j.is_lt)) =
        faceMap X (n+1) i ≫ faceMap X n j := by
  simp only [faceMap, ← X.map_comp, ← op_comp]
  congr 2
  apply Subtype.ext
  exact SimplexCategory.δ_comp_δ'' H

def objD (n : ℕ) : X.obj (op (level (n+1))) ⟶ X.obj (op (level n)) :=
  ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • faceMap X n i

theorem d_squared (n : ℕ) : objD X (n + 1) ≫ objD X n = 0 := by
  -- we start by expanding d ≫ d as a double sum
  unfold objD
  simp only [comp_sum, sum_comp, ← Finset.sum_product']
  -- then, we decompose the index set P into a subset S and its complement Sᶜ
  let P := Fin (n + 2) × Fin (n + 3)
  let S : Finset P := {ij : P | (ij.2 : ℕ) ≤ (ij.1 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  /- we are reduced to showing that two sums are equal, and this is obtained
    by constructing a bijection φ : S -> Sᶜ, which maps (i,j) to (j,i+1),
    and by comparing the terms -/
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)), ij.1.succ)
  apply Finset.sum_bij φ
  · -- φ(S) is contained in Sᶜ
    intro ij hij
    simp only [S, φ, Finset.mem_univ, Finset.compl_filter, Finset.mem_filter, true_and,
      Fin.val_succ, Fin.coe_castLT] at hij ⊢
    omega
  · -- φ : S → Sᶜ is injective
    rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using congr_arg Prod.snd h,
      by simpa [φ, Fin.castSucc_castLT] using congr_arg Fin.castSucc (congr_arg Prod.fst h)⟩
  · -- φ : S → Sᶜ is surjective
    rintro ⟨i', j'⟩ hij'
    simp only [S, Finset.mem_univ, forall_true_left, Prod.forall, Finset.compl_filter,
      not_le, Finset.mem_filter, true_and] at hij'
    refine ⟨(j'.pred <| ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero'] at hij'
    · simpa only [S, Finset.mem_univ, forall_true_left, Prod.forall, Finset.mem_filter,
        Fin.coe_castSucc, Fin.coe_pred, true_and] using Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · -- identification of corresponding terms in both sums
    rintro ⟨i, j⟩ hij
    dsimp
    simp only [zsmul_comp, comp_zsmul, smul_smul, ← neg_smul]
    congr 1
    · simp only [φ, Fin.val_succ, pow_add, pow_one, mul_neg, neg_neg, mul_one]
      apply mul_comm
    · rw [faceMap_comm]
      simpa [S] using hij

def complex : ChainComplex C ℕ :=
  ChainComplex.of (fun n => X.obj (op (level n))) (objD X) (d_squared X)

variable {X} {Y : Facesᵒᵖ ⥤ C}

def complexMap (f : X ⟶ Y) : complex X ⟶ complex Y :=
  ChainComplex.ofHom _ _ _ _ _ _ (fun n => f.app (op (level n))) fun n => by
    simp only [objD, comp_sum, sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [comp_zsmul, zsmul_comp]
    congr 1
    exact (f.naturality (face n i).op).symm

def alternating : (Facesᵒᵖ ⥤ C) ⥤ ChainComplex C ℕ where
  obj := complex
  map := complexMap
  map_id X := by ext n; rfl
  map_comp f g := by ext n; rfl

end
end GLCFacesAlternating
