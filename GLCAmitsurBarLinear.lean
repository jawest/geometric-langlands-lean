import GLCAmitsurBarPrismRows

/-! A unital linear functional contracts the first two closed coefficient rows.
A shifted simplex operator fixes the new factor and acts on the rest. This
separation lets the functional act *after* multiplication in the old slots.
No use of multiplicativity of the functional is possible in general. -/
open CategoryTheory Simplicial TensorProduct
open scoped TensorProduct
namespace GLCAmitsurBarLinear
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurBarCycles
  GLCAmitsurBarScalar GLCAmitsurBarRetract GLCAmitsurNaturalityTriple
  GLCAmitsurCofaceAlgebra GLCAmitsurPowerMaps GLCAmitsurCanonicalDiagram
  GLCAmitsurBarPrism
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {i j k : SimplexCategory}

theorem tail_formula (r : GLCAmitsurBarPrism.Pow A B i) :
    changeOf A B (tail i) r = (1 : B) ⊗ₜ[A] r := by
  have h : changeOf A B (tail i) =
      (Algebra.TensorProduct.includeRight : GLCAmitsurBarPrism.Pow A B i →ₐ[A] B ⊗[A] GLCAmitsurBarPrism.Pow A B i) := by
    apply slot_ext
    intro p x
    rw [changeOf, mapSlots_slot]
    exact slot_succ A B _ p x
  exact DFunLike.congr_fun h r

theorem shift_formula (a : i ⟶ j) (b : B) (r : GLCAmitsurBarPrism.Pow A B i) :
    changeOf A B (shift a) (b ⊗ₜ[A] r) = b ⊗ₜ[A] changeOf A B a r := by
  have h : changeOf A B (shift a) =
      Algebra.TensorProduct.map (AlgHom.id A B) (changeOf A B a) := by
    apply slot_ext
    intro p x
    rw [changeOf, mapSlots_slot]
    refine Fin.cases ?_ (fun q => ?_) p
    · change x ⊗ₜ[A] (1 : GLCAmitsurBarPrism.Pow A B j) =
        (x ⊗ₜ[A] changeOf A B a (1 : GLCAmitsurBarPrism.Pow A B i))
      rw [map_one]
    · change (1 : B) ⊗ₜ[A] slot A B (j.len+1) (a.toOrderHom q) x =
        (1 : B) ⊗ₜ[A] changeOf A B a (slot A B (i.len+1) q x)
      rw [changeOf, mapSlots_slot]
  exact DFunLike.congr_fun h (b ⊗ₜ[A] r)

variable (ε : B →ₗ[A] A) (hε : ε 1 = 1)
def erase (i : SimplexCategory) : GLCAmitsurBarPrism.Pow A B (T i) →ₗ[A] GLCAmitsurBarPrism.Pow A B i :=
  (TensorProduct.lid A (GLCAmitsurBarPrism.Pow A B i)).toLinearMap.comp (ε.rTensor (GLCAmitsurBarPrism.Pow A B i))

theorem erase_shift (a : i ⟶ j) (r : B ⊗[A] GLCAmitsurBarPrism.Pow A B i) :
    erase ε j (changeOf A B (shift a) r) = changeOf A B a (erase ε i r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add r s hr hs => rw [map_add, map_add, hr, hs, map_add, map_add]
  | tmul b s =>
    rw [shift_formula]
    change ε b • changeOf A B a s = changeOf A B a (ε b • s)
    rw [map_smul]

def lowerLin (Y : Complex A) (n : ℕ) (i : SimplexCategory) :
    F B Y n (T i) ⟶ F B Y n i := ModuleCat.ofHom ((erase ε i).rTensor (Y.X n))

theorem lower_natural (Y : Complex A) (n : ℕ) (a : i ⟶ j) :
    lowerLin ε Y n i ≫ op B Y n a = op B Y n (shift a) ≫ lowerLin ε Y n j := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro r x
  exact congrArg (fun z => z ⊗ₜ[A] x) (erase_shift ε a r).symm

include hε in
theorem lower_section (Y : Complex A) (n : ℕ) (i : SimplexCategory) :
    op B Y n (tail i) ≫ lowerLin ε Y n i = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro r x
  have eq : erase ε i (changeOf A B (tail i) r) = r := by
    rw [tail_formula]
    change ε 1 • r = r
    rw [hε, one_smul]
  exact congrArg (fun z => z ⊗ₜ[A] x) eq

variable {M : ModuleCat.{u} A} {Y : Complex A} {n : ℕ}

/-- The row primitives are computed in the coefficient module. -/
def primitive₁ (u : One B M Y n) (i : SimplexCategory) : M ⟶ F B Y n i :=
  (u _ _ (head i) - u _ _ (tail i)) ≫ lowerLin ε Y n i

def primitive₂ (v : Two B M Y n) (a : i ⟶ j) : M ⟶ F B Y n j :=
  (v _ _ _ (head i) (shift a) - v _ _ _ (tail i) (shift a) +
    v _ _ _ a (tail j)) ≫ lowerLin ε Y n j

include hε

theorem primitive₁_spec (u : One B M Y n) (hu : ClosedOne u) (a : i ⟶ j) :
    primitive₁ ε u j - primitive₁ ε u i ≫ op B Y n a = u i j a := by
  have p := hu (head i) (shift a)
  have q := hu (tail i) (shift a)
  rw [head_shift] at p
  rw [tail_shift, hu a (tail j)] at q
  unfold primitive₁
  rw [Category.assoc, lower_natural, ← Category.assoc, ← Preadditive.sub_comp,
    Preadditive.sub_comp _ _ (op B Y n (shift a)), p]
  conv_rhs => rw [← Category.comp_id (u i j a), ← lower_section ε hε Y n j, ← Category.assoc]
  congr 1
  rw [eq_sub_of_add_eq' q]
  abel

theorem primitive₂_spec (v : Two B M Y n) (hv : ClosedTwo v) (a : i ⟶ j) (b : j ⟶ k) :
    primitive₂ ε v b - primitive₂ ε v (a ≫ b) + primitive₂ ε v a ≫ op B Y n b =
      v i j k a b := by
  have p := hv (head i) (shift a) (shift b)
  have q := hv (tail i) (shift a) (shift b)
  rw [head_shift] at p
  rw [tail_shift, hv a (tail j) (shift b), tail_shift] at q
  unfold primitive₂
  rw [Category.assoc, lower_natural, ← Category.assoc, ← Preadditive.sub_comp,
    ← Preadditive.add_comp, shift_comp, p, hv a b (tail k)]
  rw [Preadditive.add_comp _ _ _ _ _ (op B Y n (shift b)),
    Preadditive.sub_comp _ _ (op B Y n (shift b))]
  rw [show v _ _ _ (tail j) (shift b) =
    v _ _ _ (shift a) (shift b) + v _ _ _ (tail i) (shift a ≫ shift b) -
    v _ _ _ (tail i) (shift a) ≫ op B Y n (shift b) +
    v _ _ _ a (tail j) ≫ op B Y n (shift b) - v _ _ _ a (b ≫ tail k) by
      rw [← q]; abel]
  conv_rhs => rw [← Category.comp_id (v i j k a b), ← lower_section ε hε Y n k, ← Category.assoc]
  congr 1
  abel

end
end GLCAmitsurBarLinear
