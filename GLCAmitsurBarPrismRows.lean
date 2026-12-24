import GLCAmitsurBarPrism

/-! Normalized coefficient cochains on composable strings. The contraction
equations below apply to cocycles, in lengths one and two. -/
open CategoryTheory Simplicial TensorProduct
open scoped TensorProduct
namespace GLCAmitsurBarPrism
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

variable (e : B →ₐ[A] A) (M : ModuleCat.{u} A) (Y : Complex A) (n : ℕ)
abbrev F (B : Type u) [CommRing B] [Algebra A B] (Y : Complex A) (n : ℕ)
    (i : SimplexCategory) := ((diagramOf B Y).obj i).X n
abbrev op (B : Type u) [CommRing B] [Algebra A B] (Y : Complex A) (n : ℕ)
    (a : i ⟶ j) : F B Y n i ⟶ F B Y n j := ((diagramOf B Y).map a).f n

def lower (e : B →ₐ[A] A) (Y : Complex A) (n : ℕ) (i : SimplexCategory) :
    F B Y n (T i) ⟶ F B Y n i := ModuleCat.ofHom ((drop e i).toLinearMap.rTensor (Y.X n))

theorem lower_op (a : i ⟶ j) :
    lower e Y n i ≫ op B Y n a = op B Y n (shift a) ≫ lower e Y n j := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro r x
  exact congrArg (fun z => z ⊗ₜ[A] x) (drop_shift e a r).symm

theorem lower_tail (i : SimplexCategory) :
    op B Y n (tail i) ≫ lower e Y n i = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro r x
  exact congrArg (fun z => z ⊗ₜ[A] x) (drop_tail e i r)

variable {M Y n}
abbrev One (B : Type u) [CommRing B] [Algebra A B] (M : ModuleCat.{u} A)
    (Y : Complex A) (n : ℕ) := ∀ i j : SimplexCategory, (i ⟶ j) → (M ⟶ F B Y n j)
abbrev Two (B : Type u) [CommRing B] [Algebra A B] (M : ModuleCat.{u} A)
    (Y : Complex A) (n : ℕ) := ∀ i j k : SimplexCategory, (i ⟶ j) → (j ⟶ k) → (M ⟶ F B Y n k)

def ClosedOne (x : One B M Y n) : Prop := ∀ {i j k} (a : i ⟶ j) (b : j ⟶ k),
  x i k (a ≫ b) = x j k b + x i j a ≫ op B Y n b
def ClosedTwo (x : Two B M Y n) : Prop := ∀ {i j k l} (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l),
  x i k l (a ≫ b) c = x j k l b c + x i j l a (b ≫ c) - x i j k a b ≫ op B Y n c

def kOne (e : B →ₐ[A] A) (x : One B M Y n) (i : SimplexCategory) : M ⟶ F B Y n i :=
  (x _ _ (head i) - x _ _ (tail i)) ≫ lower e Y n i

theorem contract_one (x : One B M Y n) (h : ClosedOne x) (a : i ⟶ j) :
    kOne e x j - kOne e x i ≫ op B Y n a = x i j a := by
  have p := h (head i) (shift a)
  have q := h (tail i) (shift a)
  rw [head_shift] at p
  rw [tail_shift, h a (tail j)] at q
  unfold kOne
  rw [Category.assoc, lower_op, ← Category.assoc, ← Preadditive.sub_comp,
    Preadditive.sub_comp _ _ (op B Y n (shift a)), p]
  have eq : x _ _ (shift a) + x _ _ (head i) ≫ op B Y n (shift a) - x _ _ (tail j) -
      (x _ _ (head i) ≫ op B Y n (shift a) - x _ _ (tail i) ≫ op B Y n (shift a)) =
      x _ _ a ≫ op B Y n (tail j) := by
    rw [eq_sub_of_add_eq' q]
    abel
  rw [eq, Category.assoc, lower_tail, Category.comp_id]

def kTwo (e : B →ₐ[A] A) (x : Two B M Y n) (a : i ⟶ j) : M ⟶ F B Y n j :=
  (x _ _ _ (head i) (shift a) - x _ _ _ (tail i) (shift a) +
    x _ _ _ a (tail j)) ≫ lower e Y n j

theorem kTwo_unit (x : Two B M Y n)
    (hl : ∀ {i j} (a : i ⟶ j), x i i j (𝟙 i) a = 0)
    (hr : ∀ {i j} (a : i ⟶ j), x i j j a (𝟙 j) = 0) (i : SimplexCategory) :
    kTwo e x (𝟙 i) = 0 := by
  simp [kTwo, shift_id, hl, hr]

theorem contract_two (x : Two B M Y n) (h : ClosedTwo x) (a : i ⟶ j) (b : j ⟶ k) :
    kTwo e x b - kTwo e x (a ≫ b) + kTwo e x a ≫ op B Y n b = x i j k a b := by
  have p := h (head i) (shift a) (shift b)
  have q := h (tail i) (shift a) (shift b)
  rw [head_shift] at p
  rw [tail_shift, h a (tail j) (shift b), tail_shift] at q
  unfold kTwo
  rw [Category.assoc, lower_op, ← Category.assoc, ← Preadditive.sub_comp,
    ← Preadditive.add_comp, shift_comp, p, h a b (tail k)]
  rw [Preadditive.add_comp _ _ _ _ _ (op B Y n (shift b)),
    Preadditive.sub_comp _ _ (op B Y n (shift b))]
  rw [show x _ _ _ (tail j) (shift b) =
    x _ _ _ (shift a) (shift b) + x _ _ _ (tail i) (shift a ≫ shift b) -
    x _ _ _ (tail i) (shift a) ≫ op B Y n (shift b) +
    x _ _ _ a (tail j) ≫ op B Y n (shift b) - x _ _ _ a (b ≫ tail k) by
      rw [← q]; abel]
  conv_rhs => rw [← Category.comp_id (x i j k a b), ← lower_tail e Y n k, ← Category.assoc]
  congr 1
  abel

end
end GLCAmitsurBarPrism
