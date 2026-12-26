import GLCAmitsurBarLinearImage
import GLCAmitsurBarVerticalPair

/-! Replace the algebra evaluation in the vertical prism by a linear
functional. The head calculation is an equality of linear maps on tensors.
The shifted operators only affect the remaining slots. -/
open CategoryTheory Simplicial TensorProduct
open scoped TensorProduct
namespace GLCAmitsurBarLinear
open GLCAmitsurBarVertical
open GLCAmitsurBarPrism GLCAmitsurBarObstruction GLCAmitsurBarClass
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurBarCycles
  GLCAmitsurBarScalar GLCAmitsurBarRetract GLCAmitsurNaturalityTriple
  GLCAmitsurCofaceAlgebra GLCAmitsurPowerMaps GLCAmitsurCanonicalDiagram
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {i j k l : SimplexCategory}


variable (ε : B →ₗ[A] A)

def discard (ε : B →ₗ[A] A) (Y : Complex A) (i : SimplexCategory) :
    (diagramOf B Y).obj (T i) ⟶ (diagramOf B Y).obj i where
  f n := lowerLin ε Y n i
  comm' := by
    intro m n _
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b y
    rfl

theorem erase_head (i : SimplexCategory) (r : B ⊗[A] A) :
    erase ε i (changeOf A B (head i) r) = evalLin ε r • (1 : GLCAmitsurBarPrism.Pow A B i) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add r s hr hs => rw [map_add, map_add, hr, hs, map_add, add_smul]
  | tmul b a =>
    have h : changeOf A B (head i) (b ⊗ₜ[A] (1 : A)) =
        b ⊗ₜ[A] (1 : GLCAmitsurBarPrism.Pow A B i) := by
      change changeOf A B (head i) (slot A B (⦋0⦌.len+1) 0 b) = _
      rw [changeOf, mapSlots_slot]
      rfl
    rw [show b ⊗ₜ[A] a = a • (b ⊗ₜ[A] (1 : A)) by
      rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one]]
    rw [map_smul, h, map_smul, map_smul, smul_assoc]
    change a • ε b • (1 : GLCAmitsurBarPrism.Pow A B i) = a • (ε b • (1 : A)) • _
    rw [smul_eq_mul, mul_one]

theorem head_eval (Y : Complex A) (i : SimplexCategory) (n : ℕ) :
    op B Y n (head i) ≫ lowerLin ε Y n i = (leaveLin ε Y).f n ≫ gen B Y i n := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro r y
  change erase ε i (changeOf A B (head i) r) ⊗ₜ[A] y =
    (1 : GLCAmitsurBarPrism.Pow A B i) ⊗ₜ[A] (evalLin ε r • y)
  rw [erase_head, TensorProduct.smul_tmul]

variable {M : ModuleCat.{u} A} {Y : Complex A} {n : ℕ}

def primitive₃ (ε : B →ₗ[A] A) (x : Three B M Y n) (a : i ⟶ j) (b : j ⟶ k) :
    M ⟶ F B Y n k :=
  (x _ _ _ _ (head i) (shift a) (shift b) - x _ _ _ _ (tail i) (shift a) (shift b) +
    x _ _ _ _ a (tail j) (shift b) - x _ _ _ _ a b (tail k)) ≫ lowerLin ε Y n k

variable (hε : ε 1 = 1)
include hε

theorem prism₁ (x : One B M Y n) (a : i ⟶ j) :
    primitive₁ ε x j - primitive₁ ε x i ≫ op B Y n a + primitive₂ ε (nextOne x) a = x i j a := by
  unfold primitive₁ primitive₂ nextOne
  rw [Category.assoc, lower_natural, ← Category.assoc, ← Preadditive.sub_comp,
    ← Preadditive.add_comp, head_shift, tail_shift,
    Preadditive.sub_comp _ _ (op B Y n (shift a))]
  conv_rhs => rw [← Category.comp_id (x i j a), ← lower_section ε hε Y n j, ← Category.assoc]
  congr 1
  abel

theorem prism₂ (x : Two B M Y n) (a : i ⟶ j) (b : j ⟶ k) :
    primitive₃ ε (nextTwo x) a b + (primitive₂ ε x b - primitive₂ ε x (a ≫ b) +
      primitive₂ ε x a ≫ op B Y n b) = x i j k a b := by
  unfold primitive₃ primitive₂ nextTwo
  rw [Category.assoc _ (lowerLin ε Y n j), lower_natural,
    ← Category.assoc _ (op B Y n (shift b)) (lowerLin ε Y n k), ← Preadditive.sub_comp _ _ (lowerLin ε Y n k),
    ← Preadditive.add_comp _ _ _ _ _ (lowerLin ε Y n k),
    ← Preadditive.add_comp _ _ _ _ _ (lowerLin ε Y n k), head_shift, tail_shift, tail_shift,
    shift_comp, Preadditive.add_comp _ _ _ _ _ (op B Y n (shift b)),
    Preadditive.sub_comp _ _ (op B Y n (shift b))]
  conv_rhs => rw [← Category.comp_id (x i j k a b), ← lower_section ε hε Y n k, ← Category.assoc]
  congr 1
  abel


end
end GLCAmitsurBarLinear
