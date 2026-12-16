import GLCSpectralNoncompact
import Mathlib.CategoryTheory.Localization.StructuredArrow
import Mathlib.CategoryTheory.Types
import Mathlib.Tactic.Abel

/-!
# Strict exterior dg modules and quasi-isomorphisms

A graded module is presented by its total space. Homogeneous elements
generate it under finite sums, and linear forms supported in a single
degree separate that piece. The degree −1 square-zero operator is the
action of ε. Strict morphisms preserve degrees and both operators.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
variable (k : Type u) [Field k]

structure DG where
  V : Type u
  [group : AddCommGroup V]
  [mod : Module k V]
  M : Mixed k V
  generate : ∀ R : V → Prop, R 0 → (∀ x y, R x → R y → R (x+y)) →
    (∀ j, ∀ x ∈ M.gr j, R x) → ∀ x, R x
  separate : ∀ j, ∀ x ∈ M.gr j, (∀ l : V →ₗ[k] k,
    (∀ i, i ≠ j → ∀ y ∈ M.gr i, l y = 0) → l x = 0) → x = 0

attribute [instance] DG.group DG.mod

instance dgCategory : Category (DG k) where
  Hom X Y := {f : X.V →ₗ[k] Y.V // dgMap X.M Y.M f}
  id X := ⟨LinearMap.id, fun _ _ h => h, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.val.comp f.val, fun i x h => g.property.1 i _ (f.property.1 i x h),
    fun x => by simp only [LinearMap.comp_apply, f.property.2.1, g.property.2.1],
    fun x => by simp only [LinearMap.comp_apply, f.property.2.2, g.property.2.2]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Surjectivity on cycles modulo boundaries and reflection of boundaries. -/
def qis : MorphismProperty (DG k) := fun X Y f =>
  (∀ j, ∀ y ∈ Y.M.gr j, Y.M.diff y = 0 →
    ∃ x ∈ X.M.gr j, X.M.diff x = 0 ∧
      ∃ z ∈ Y.M.gr (j-1), Y.M.diff z + f.val x = y) ∧
  (∀ j, ∀ x ∈ X.M.gr j, X.M.diff x = 0 →
    (∃ z ∈ Y.M.gr (j-1), Y.M.diff z = f.val x) →
    ∃ t ∈ X.M.gr (j-1), X.M.diff t = x)

abbrev resolved : DG k where
  V := P k
  M := {
    gr := piece k
    diff := d k
    act := (ε : k[ε]) • (LinearMap.id : P k →ₗ[k] P k)
    up := fun _ _ h => d_degree k h
    down := fun j x h => by
      rw [show j-1 = -1+j by omega]
      exact action_degree k (generators k).2.1 h
    dd := square_zero k
    aa := fun x => by simp [smul_smul]
    da := fun x => by simp [(d_eps k x).1, (d_eps k x).2] }
  generate := by
    intro R hz ha hg x
    induction x using Finsupp.induction_linear with
    | zero => exact hz
    | add x y hx hy => exact ha _ _ hx hy
    | single n a =>
      rw [show Finsupp.single n a =
          a.fst • gen k n + a.snd • ((ε : k[ε]) • gen k n) by
        rw [gen, Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single,
          ← Finsupp.single_add, smul_eq_mul, mul_one, ← (coordinates k a _ _).mpr ⟨rfl,rfl⟩]]
      exact ha _ _ (hg _ _ (Submodule.smul_mem _ _ (gen_degree k n)))
        (hg _ _ (Submodule.smul_mem _ _ (action_degree k (generators k).2.1 (gen_degree k n))))
  separate := by
    intro j x hx h
    apply Finsupp.ext
    intro n
    apply TrivSqZeroExt.ext
    · by_cases he : j+2*(n : ℤ) = 0
      · exact h (coeff k n) (fun i hi y hy => (hy n).1 (by omega))
      · exact (hx n).1 he
    · by_cases he : j+2*(n : ℤ) = -1
      · exact h ((TrivSqZeroExt.sndHom k k).comp (Finsupp.lapply n))
          (fun i hi y hy => (hy n).2 (by omega))
      · exact (hx n).2 he

abbrev point (n : ℕ) : DG k where
  V := k
  M := shifted k n
  generate := by
    intro R _ _ hg x
    exact hg (-2*n) x ((shifted_degree _ _ _).mpr (by omega))
  separate := by
    intro j x hx h
    by_cases he : j+2*(n : ℤ) = 0
    · exact h LinearMap.id (fun _ hi _ hy => (shifted_degree _ _ _).mp hy (by omega))
    · exact (shifted_degree _ _ _).mp hx he

abbrev points : DG k where
  V := ℕ →₀ k
  M := sumTarget k
  generate := by
    intro R hz ha hg x
    induction x using Finsupp.induction_linear with
    | zero => exact hz
    | add x y hx hy => exact ha _ _ hx hy
    | single n a =>
      exact hg (-2*n) _ ((inj_dg n).1 _ a ((shifted_degree _ _ _).mpr (by omega)))
  separate := by
    intro j x hx h
    apply Finsupp.ext
    intro n
    by_cases he : j+2*(n : ℤ) = 0
    · exact h (Finsupp.lapply n) (fun i hi y hy => hy n (by omega))
    · exact hx n he

def augmentation : resolved k ⟶ point k 0 :=
  ⟨proj k, fun j x hx => (shifted_degree 0 j _).mpr
    (fun h => (projection k).2.2 j (by omega) x hx),
    fun x => by change proj k ((ε : k[ε]) • x) = 0; simp [proj, coeff_aug, aug_fst],
    (projection k).2.1⟩

theorem augmentation_qis : qis k (augmentation k) := by
  constructor
  · intro j y hy _
    by_cases h : j = 0
    · subst j
      refine ⟨y • gen k 0, Submodule.smul_mem _ _ (by simpa using gen_degree k 0),
        ?_, 0, Submodule.zero_mem _, ?_⟩
      · change d k (y • gen k 0) = 0
        rw [map_smul, (d_gen k).1, smul_zero]
      · change (0 : k) + proj k (y • gen k 0) = y
        simp [proj, coeff_gen]
    · exact ⟨0, Submodule.zero_mem _, map_zero _, 0, Submodule.zero_mem _, by
        rw [map_zero, map_zero, zero_add]
        exact ((shifted_degree _ _ _).mp hy (by omega)).symm⟩
  · rintro j x hx hd ⟨z, _, hz⟩
    exact (exact_iff k j x hx).mp ⟨hd, hz.symm⟩

end
end GLCSpectral
