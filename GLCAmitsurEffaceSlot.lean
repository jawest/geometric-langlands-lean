import GLCAmitsurWordNatural

/-! Move, rather than evaluate, the fresh Amitsur slot.
The target changes to the first tensor stage. -/
open CategoryTheory Simplicial
namespace GLCAmitsurEfface
open GLCAmitsurWord GLCAmitsurWord.Word
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  GLCAmitsurBarRetract GLCAmitsurBarPrism GLCAmitsurBarLinear
  GLCAmitsurBarVertical GLCAmitsurBarScalar
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
variable {i j k l : SimplexCategory}
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y Z U : Complex A}

open GLCAmitsurPowerMaps GLCAmitsurCofaceAlgebra GLCAmitsurCanonicalDiagram
open scoped TensorProduct
local notation "P" => GLCAmitsurBarPrism.Pow A B

variable (B)
abbrev big (Y : Complex A) := stage B Y ⦋0⦌
abbrev inc (Y : Complex A) : Y ⟶ big B Y := unitAt B Y ⦋0⦌

def route (Y : Complex A) (i : SimplexCategory) (n : ℕ) :
    F B Y n (T i) ⟶ F B (big B Y) n i :=
  ModuleCat.ofHom <|
    (TensorProduct.assoc A (P i) (P ⦋0⦌) (Y.X n)).toLinearMap.comp
      (((((Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] A).toLinearMap.lTensor (P i)).comp
        (TensorProduct.comm A B (P i)).toLinearMap).rTensor (Y.X n)))

theorem route_apply (Y : Complex A) (i : SimplexCategory) (n : ℕ)
    (b : B) (r : P i) (y : Y.X n) :
    (route B Y i n).hom ((b ⊗ₜ[A] r) ⊗ₜ[A] y) =
      r ⊗ₜ[A] ((b ⊗ₜ[A] (1:A)) ⊗ₜ[A] y) := rfl

def move (Y : Complex A) (i : SimplexCategory) :
    stage B Y (T i) ⟶ stage B (big B Y) i where
  f := route B Y i
  comm' := by
    intro m n _
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro z y
    change _ = _
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => rw [TensorProduct.add_tmul,map_add,map_add,hx,hz]
    | tmul => rfl

theorem route_natural (Y : Complex A) (n : ℕ) (a : i ⟶ j) :
    route B Y i n ≫ op B (big B Y) n a = op B Y n (shift a) ≫ route B Y j n := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro z y
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => rw [TensorProduct.add_tmul,map_add,map_add,hx,hz]
  | tmul b r =>
    change _ = (route B Y j n).hom (changeOf A B (shift a) (b ⊗ₜ[A] r) ⊗ₜ[A] y)
    rw [shift_formula]
    rfl

theorem route_tail (Y : Complex A) (i : SimplexCategory) (n : ℕ) :
    op B Y n (tail i) ≫ route B Y i n = (tensorMap B (inc B Y) i).f n := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro r y
  change (route B Y i n).hom (changeOf A B (tail i) r ⊗ₜ[A] y) = _
  rw [tail_formula]
  rfl

theorem route_head (Y : Complex A) (i : SimplexCategory) (n : ℕ) :
    op B Y n (head i) ≫ route B Y i n = (unitAt B (big B Y) i).f n := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro z y
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => rw [TensorProduct.add_tmul,map_add,map_add,hx,hz]
  | tmul b a =>
    change A at a
    have h : changeOf A B (head i) (b ⊗ₜ[A] (1 : A)) = b ⊗ₜ[A] (1 : P i) := by
      change changeOf A B (head i) (slot A B (⦋0⦌.len+1) 0 b) = _
      rw [changeOf, mapSlots_slot]
      rfl
    rw [show b ⊗ₜ[A] a = a • (b ⊗ₜ[A] (1 : A)) by
      rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one]]
    rw [← TensorProduct.smul_tmul',map_smul,map_smul]
    congr 1
    change (route B Y i n).hom (changeOf A B (head i) (b ⊗ₜ[A] 1) ⊗ₜ[A] y) = _
    rw [h]
    rfl

end
end GLCAmitsurEfface
