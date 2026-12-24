import GLCAmitsurBarPrismRange

/-! The horizontal prism formulas for arbitrary coefficient cochains,
retaining the terms from the subsequent column. -/
open CategoryTheory Simplicial TensorProduct
open scoped TensorProduct
namespace GLCAmitsurBarVertical
open GLCAmitsurBarPrism GLCAmitsurBarObstruction GLCAmitsurBarClass
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurBarCycles
  GLCAmitsurBarScalar GLCAmitsurBarRetract GLCAmitsurNaturalityTriple
  GLCAmitsurCofaceAlgebra GLCAmitsurPowerMaps GLCAmitsurCanonicalDiagram
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {i j k l : SimplexCategory}

variable {M : ModuleCat.{u} A} {Y : Complex A} {n : ℕ} (e : B →ₐ[A] A)

abbrev Three (B : Type u) [CommRing B] [Algebra A B] (M : ModuleCat.{u} A)
    (Y : Complex A) (n : ℕ) := ∀ i j k l : SimplexCategory,
      (i ⟶ j) → (j ⟶ k) → (k ⟶ l) → (M ⟶ F B Y n l)

def nextOne (x : One B M Y n) : Two B M Y n :=
  fun i j k a b => x j k b - x i k (a ≫ b) + x i j a ≫ op B Y n b

def nextTwo (x : Two B M Y n) : Three B M Y n :=
  fun i j k l a b c => x j k l b c - x i k l (a ≫ b) c +
    x i j l a (b ≫ c) - x i j k a b ≫ op B Y n c

def kThree (e : B →ₐ[A] A) (x : Three B M Y n) (a : i ⟶ j) (b : j ⟶ k) :
    M ⟶ F B Y n k :=
  (x _ _ _ _ (head i) (shift a) (shift b) - x _ _ _ _ (tail i) (shift a) (shift b) +
    x _ _ _ _ a (tail j) (shift b) - x _ _ _ _ a b (tail k)) ≫ lower e Y n k

theorem prism_one (x : One B M Y n) (a : i ⟶ j) :
    kOne e x j - kOne e x i ≫ op B Y n a + kTwo e (nextOne x) a = x i j a := by
  unfold kOne kTwo nextOne
  rw [Category.assoc, lower_op, ← Category.assoc, ← Preadditive.sub_comp,
    ← Preadditive.add_comp, head_shift, tail_shift,
    Preadditive.sub_comp _ _ (op B Y n (shift a))]
  conv_rhs => rw [← Category.comp_id (x i j a), ← lower_tail e Y n j, ← Category.assoc]
  congr 1
  abel

theorem prism_two (x : Two B M Y n) (a : i ⟶ j) (b : j ⟶ k) :
    kThree e (nextTwo x) a b + (kTwo e x b - kTwo e x (a ≫ b) +
      kTwo e x a ≫ op B Y n b) = x i j k a b := by
  unfold kThree kTwo nextTwo
  rw [Category.assoc _ (lower e Y n j), lower_op,
    ← Category.assoc _ (op B Y n (shift b)) (lower e Y n k), ← Preadditive.sub_comp _ _ (lower e Y n k),
    ← Preadditive.add_comp _ _ _ _ _ (lower e Y n k),
    ← Preadditive.add_comp _ _ _ _ _ (lower e Y n k), head_shift, tail_shift, tail_shift,
    shift_comp, Preadditive.add_comp _ _ _ _ _ (op B Y n (shift b)),
    Preadditive.sub_comp _ _ (op B Y n (shift b))]
  conv_rhs => rw [← Category.comp_id (x i j k a b), ← lower_tail e Y n k, ← Category.assoc]
  congr 1
  abel

end
end GLCAmitsurBarVertical
