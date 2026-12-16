import GLCSpectralSum
import Mathlib.Algebra.DirectSum.Module

/-!
# The direct-sum comparison for the resolved augmentation

The diagonal sends eₙ to 1 in the n-th shifted summand. Each input has
finite support. There is no finite set of summands valid for every input,
and a degree −1 homotopy cannot change any coefficient.
-/

open DualNumber
open scoped DirectSum
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000
variable (k : Type u) [Field k]

/-- Degree-zero maps into the coproduct, before dividing by homotopy. -/
def toSum : Submodule k (P k →ₗ[k] (ℕ →₀ k)) where
  carrier := {f | signed (sumTarget k) 0 f}
  zero_mem' := by simp [signed]
  add_mem' := fun hf hg => ⟨fun j x hx => Submodule.add_mem _ (hf.1 j x hx) (hg.1 j x hx),
    fun x => by simp [hf.2, hg.2, smul_add]⟩
  smul_mem' := fun r _ hf => ⟨fun j x hx => Submodule.smul_mem _ r (hf.1 j x hx),
    fun x => by simp [hf.2, sign]⟩

theorem sum_closed (f : toSum k) : homDiff (sumTarget k) 0 f.val = 0 :=
  trivial_diff (G := sumPiece k) f.property

theorem sum_homotopy (f g : toSum k) :
    homotopic (sumTarget k) f.val g.val ↔ f = g :=
  (trivial_homotopic (sumPiece k) _ _).trans Subtype.val_injective.eq_iff

theorem shifted_classes (n : ℕ) (f g : toBase k (2*n)) :
    homDiff (shifted k n) 0 f.val = 0 ∧
    (homotopic (shifted k n) f.val g.val ↔ f = g) := by
  let G := fun j : ℤ => plain k (j+2*n)
  exact ⟨trivial_diff (G := G) ((shifted_signed n _).mpr f.property),
    (trivial_homotopic G _ _).trans Subtype.val_injective.eq_iff⟩

/-- Any sequence defines a map to the direct sum because inputs are
finite sums of free generators. -/
def diagonal (r : ℕ → k) : toSum k :=
  ⟨extend (sumTarget k) 0 (fun n => inj k n (r n)), extend_signed _ _ (by
    intro n
    rw [add_zero]
    apply (inj_dg n).1
    rw [shifted_degree]
    intro h
    omega)⟩

theorem diagonal_gen (r : ℕ → k) (n : ℕ) :
    (diagonal k r).val (gen k n) = Finsupp.single n (r n) :=
  extend_gen _ _ _ _

def readSum : toSum k ≃ₗ[k] (ℕ → k) where
  toFun f n := f.val (gen k n) n
  invFun := diagonal k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  right_inv r := by funext n; simp [diagonal_gen]
  left_inv f := by
    apply Subtype.ext
    apply signed_ext (sumTarget k) (diagonal k _).property f.property
    intro n
    rw [diagonal_gen]
    apply Finsupp.ext
    intro m
    by_cases h : n = m
    · subst m
      simp
    · rw [Finsupp.single_apply, if_neg h]
      exact (f.property.1 _ _ (gen_degree k n) m (by omega)).symm

/-- The component is obtained by actual postcomposition with the
projection of the sum. -/
def component (n : ℕ) (f : toSum k) : toBase k (2*n) :=
  ⟨(Finsupp.lapply n).comp f.val, by
    constructor
    · intro j x hx h
      exact f.property.1 _ _ hx n (by omega)
    · intro a x
      have h := signed_aug (M := sumTarget k) (i := 0) rfl f.property a x
      simp [h]⟩

def homProduct : toSum k ≃ₗ[k] (∀ n : ℕ, toBase k (2*n)) where
  toFun f n := component k n f
  invFun s := diagonal k (fun n => evenHom k n (s n))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := (readSum k).left_inv f
  right_inv s := by
    funext n
    apply (evenHom k n).injective
    exact congrFun ((readSum k).right_inv (fun m => evenHom k m (s m))) n

/-- Each summand acts by postcomposition with the coproduct injection. -/
def postInj (n : ℕ) : toBase k (2*n) →ₗ[k] toSum k where
  toFun f := ⟨(inj k n).comp f.val, by
    have hf := (shifted_signed n _).mpr f.property
    refine ⟨fun j x hx => (inj_dg n).1 _ _ (hf.1 _ _ hx), ?_⟩
    intro x
    simp only [LinearMap.comp_apply, hf.2, map_smul, (inj_dg n).2.1]⟩
  map_add' _ _ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact map_add (inj k n) _ _
  map_smul' r f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact map_smul (inj k n) r (f.val x)

abbrev finiteMaps := ⨁ n : ℕ, toBase k (2*n)

def comparison : finiteMaps k →ₗ[k] toSum k :=
  DirectSum.toModule k ℕ (toSum k) (postInj k)

theorem comparison_of (n : ℕ) (f : toBase k (2*n)) :
    comparison k (DirectSum.of (fun j : ℕ => ↥(toBase k (2*j))) n f) = postInj k n f :=
  DirectSum.toModule_lof k (φ := postInj k) n f

theorem comparison_coord (s : finiteMaps k) (n : ℕ) :
    homProduct k (comparison k s) n = s n := by
  induction s using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]; rfl
  | add a b ha hb =>
    rw [map_add, map_add, Pi.add_apply, ha, hb]
    rfl
  | of m f =>
    rw [comparison_of]
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (Finsupp.single m (f.val x)) n = _
    by_cases h : m = n
    · subst m
      rw [DirectSum.of_eq_same, Finsupp.single_eq_same]
    · rw [DirectSum.of_eq_of_ne (β := fun j : ℕ => ↥(toBase k (2*j))) m n f h, Finsupp.single_apply, if_neg h]
      rfl

theorem comparison_injective : Function.Injective (comparison k) := by
  intro s t h
  apply DirectSum.ext
  intro n
  rw [← comparison_coord k s n, ← comparison_coord k t n, h]

/-- A map is homotopic to an element of the comparison image exactly
when there is a single finite support bound for its components. -/
theorem finite_iff (f : toSum k) :
    (∃ s, homotopic (sumTarget k) (comparison k s).val f.val) ↔
      ∃ S : Finset ℕ, ∀ n ∉ S, homProduct k f n = 0 := by
  classical
  simp only [sum_homotopy]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨s.support, fun n hn => ?_⟩
    rw [comparison_coord]
    exact not_ne_iff.mp (fun h => hn (DFinsupp.mem_support_iff.mpr h))
  · rintro ⟨S, hS⟩
    let s : finiteMaps k := DFinsupp.mk (β := fun j : ℕ => ↥(toBase k (2*j)))
      S (fun n => homProduct k f n.val)
    refine ⟨s, (homProduct k).injective ?_⟩
    funext n
    rw [comparison_coord]
    by_cases h : n ∈ S
    · exact DFinsupp.mk_of_mem h
    · rw [hS n h]
      exact DFinsupp.mk_of_not_mem h

def infiniteMap := diagonal k (fun _ => 1)

theorem infinite_coeff (n : ℕ) :
    (homProduct k (infiniteMap k) n).val = coeff k n := by
  have h : homProduct k (infiniteMap k) n = ⟨coeff k n, coeff_degree k n⟩ := by
    apply (evenHom k n).injective
    change (diagonal k (fun _ => 1)).val (gen k n) n = coeff k n (gen k n)
    rw [diagonal_gen, coeff_gen, Finsupp.single_eq_same]
  rw [h]

theorem missed : ¬ ∃ s, homotopic (sumTarget k) (comparison k s).val (infiniteMap k).val := by
  intro h
  obtain ⟨S, hS⟩ := (finite_iff k _).mp h
  let n := S.sup id + 1
  have hn : n ∉ S := by
    intro hmem
    exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) hmem)
  have hv := infinite_coeff k n
  rw [hS n hn] at hv
  exact zero_ne_one ((DFunLike.congr_fun hv (gen k n)).trans (coeff_gen k n))

/-- Explicit homotopy classes for the target coproduct. -/
def sumRelation : Setoid (toSum k) where
  r f g := homotopic (sumTarget k) f.val g.val
  iseqv := by
    constructor
    · intro f
      exact (sum_homotopy k f f).mpr rfl
    · intro f g h
      exact (sum_homotopy k g f).mpr ((sum_homotopy k f g).mp h).symm
    · intro f g l h h'
      exact (sum_homotopy k f l).mpr
        (((sum_homotopy k f g).mp h).trans ((sum_homotopy k g l).mp h'))

/-- Passing to homotopy classes still gives the entire product. -/
def classProduct : Quotient (sumRelation k) ≃ (∀ n : ℕ, toBase k (2*n)) where
  toFun q := Quotient.liftOn q (homProduct k) (by
    intro f g h
    exact congrArg (homProduct k) ((sum_homotopy k f g).mp h))
  invFun s := Quotient.mk _ ((homProduct k).symm s)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ f =>
      exact congrArg (Quotient.mk (sumRelation k)) ((homProduct k).symm_apply_apply f)
  right_inv := (homProduct k).apply_symm_apply

def classComparison (s : finiteMaps k) : Quotient (sumRelation k) :=
  Quotient.mk _ (comparison k s)

theorem class_coord (s : finiteMaps k) (n : ℕ) :
    classProduct k (classComparison k s) n = s n := comparison_coord k s n

theorem homotopy_noncompact :
    Function.Injective (classComparison k) ∧ ¬ Function.Surjective (classComparison k) := by
  constructor
  · intro s t h
    exact comparison_injective k ((sum_homotopy k _ _).mp (Quotient.exact h))
  · intro h
    obtain ⟨s, hs⟩ := h (Quotient.mk _ (infiniteMap k))
    exact missed k ⟨s, Quotient.exact hs⟩

end
end GLCSpectral
