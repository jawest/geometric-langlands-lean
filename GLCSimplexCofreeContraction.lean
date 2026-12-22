import GLCSimplexCofreeCochains
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! The actual alternating row is contractible above degree zero on simplex-cofree cochains. -/
open CategoryTheory CategoryTheory.Limits Simplicial
open scoped BigOperators
namespace GLCSimplexCofreeCochains
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
variable {A : Type u} [CommRing A] (Δ : SimplexCategory) (M : ModuleCat.{u} A)

abbrev alternating := AlgebraicTopology.AlternatingCofaceMapComplex.obj (cofree Δ M)
local notation "K" => alternating Δ M

theorem d_apply (p : ℕ) (g : (⦋p⦌ ⟶ Δ) → M) (a : ⦋p+1⦌ ⟶ Δ) :
    ((K).d p (p+1) g : (⦋p+1⦌ ⟶ Δ) → M) a =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val • g (SimplexCategory.δ i ≫ a) := by
  have e : (K).d p (p+1) =
      AlgebraicTopology.AlternatingCofaceMapComplex.objD (cofree Δ M) p :=
    CochainComplex.of_d _ _ _ p
  rw [e]
  unfold AlgebraicTopology.AlternatingCofaceMapComplex.objD
  change ((∑ i : Fin (p+2), (-1 : ℤ)^i.val • (cofree Δ M).map (SimplexCategory.δ i)).hom g :
    (⦋p+1⦌ ⟶ Δ) → M) a = _
  simp only [ModuleCat.hom_sum, ModuleCat.hom_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply]
  change (∑ i : Fin (p+2), (fun a' : ⦋p+1⦌ ⟶ Δ =>
    (-1 : ℤ)^i.val • g (SimplexCategory.δ i ≫ a'))) a = _
  rw [Finset.sum_apply]

abbrev lowerAlt (p : ℕ) : (K).X (p+1) ⟶ (K).X p := lower Δ M p

/-- In positive degrees the two homotopy terms add to the identity,
with opposite signs in the shared sum. -/
theorem contraction_succ (p : ℕ) :
    (K).d (p+1) (p+2) ≫ lowerAlt Δ M (p+1) +
      lowerAlt Δ M p ≫ (K).d p (p+1) = 𝟙 ((K).X (p+1)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro g
  funext a
  change (((K).d (p+1) (p+2) g : (⦋p+2⦌ ⟶ Δ) → M) (prependZero a) +
    ((K).d p (p+1) (lower Δ M p g) : (⦋p+1⦌ ⟶ Δ) → M) a) = g a
  rw [d_apply,d_apply,Fin.sum_univ_succ]
  rw [prepend_face_zero]
  simp only [Fin.val_zero, pow_zero, one_smul]
  have heq : (∑ i : Fin (p+2), (-1 : ℤ)^i.succ.val • g (SimplexCategory.δ i.succ ≫ prependZero a)) =
      -(∑ i : Fin (p+2), (-1 : ℤ)^i.val • (lower Δ M p g) (SimplexCategory.δ i ≫ a)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [prepend_face_succ, Fin.val_succ, pow_succ, mul_smul, neg_smul, one_smul, smul_neg]
    rfl
  rw [heq]
  abel

/-- Every positive-degree cocycle is a boundary in the actual alternating row. -/
theorem exact_succ (p : ℕ) : (K).ExactAt (p+1) := by
  rw [HomologicalComplex.exactAt_iff' _ p (p+1) (p+2)
    (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  change Function.Exact ((K).d p (p+1)).hom ((K).d (p+1) (p+2)).hom
  intro x
  constructor
  · intro hx
    have h := CategoryTheory.congr_fun (contraction_succ Δ M p) x
    change lowerAlt Δ M (p+1) ((K).d (p+1) (p+2) x) +
      (K).d p (p+1) (lowerAlt Δ M p x) = x at h
    rw [hx, map_zero, zero_add] at h
    exact ⟨lowerAlt Δ M p x, h⟩
  · rintro ⟨y,rfl⟩
    exact CategoryTheory.congr_fun ((K).d_comp_d p (p+1) (p+2)) y

end
end GLCSimplexCofreeCochains
