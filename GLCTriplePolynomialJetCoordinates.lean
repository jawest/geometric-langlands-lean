import GLCTriplePolynomialCoordinates

open Algebra TensorProduct MvPolynomial
open GLCJet.SecondDiagonal
namespace GLCJet.TripleCoordinates
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2400
variable (k : Type u) [CommRing k] (σ : Type v)

def aug : D k σ →ₐ[A k σ] A k σ := MvPolynomial.aeval (fun _ => 0)
def variableIdeal : Ideal (D k σ) :=
  Ideal.span (Set.range (MvPolynomial.X : σ ⊕ σ → D k σ))

theorem aug_right1 :
    ((aug k σ).restrictScalars k).comp (right1 k σ) = AlgHom.id k (A k σ) := by
  apply MvPolynomial.algHom_ext
  intro i
  change aug k σ (right1 k σ (X i)) = X i
  rw [right1, MvPolynomial.aeval_X, map_add, aug, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, add_zero]
  rfl

theorem aug_right2 :
    ((aug k σ).restrictScalars k).comp (right2 k σ) = AlgHom.id k (A k σ) := by
  apply MvPolynomial.algHom_ext
  intro i
  change aug k σ (right2 k σ (X i)) = X i
  rw [right2, MvPolynomial.aeval_X, map_add, map_add, aug, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X, add_zero, add_zero]
  rfl

theorem collapse_coordinates :
    ((aug k σ).comp (coordinates k σ)).restrictScalars k = collapse k (A k σ) := by
  apply Algebra.TensorProduct.ext'
  intro a bc
  induction bc using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    change aug k σ (coordinates k σ (a ⊗ₜ[k] (b ⊗ₜ[k] c))) =
      collapse k (A k σ) (a ⊗ₜ[k] (b ⊗ₜ[k] c))
    rw [collapse_tmul, ← points_multiply]
    simp only [map_mul,eval_point0,eval_point1,eval_point2]
    have h₁ : aug k σ (right1 k σ b) = b := AlgHom.congr_fun (aug_right1 k σ) b
    have h₂ : aug k σ (right2 k σ c) = c := AlgHom.congr_fun (aug_right2 k σ) c
    rw [h₁,h₂,aug,MvPolynomial.aeval_C]
    rfl
  | add b c hb hc =>
    simpa only [tmul_add,map_add] using congrArg₂ (· + ·) hb hc

theorem ker_aug : RingHom.ker (aug k σ).toRingHom = variableIdeal k σ := by
  let q := Ideal.Quotient.mkₐ (A k σ) (variableIdeal k σ)
  have hX i : q (MvPolynomial.X i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  have h : q = (Algebra.ofId (A k σ) _).comp (aug k σ) := by
    apply MvPolynomial.algHom_ext
    intro i
    change q (MvPolynomial.X i) = algebraMap (A k σ) _ (MvPolynomial.aeval (fun _ : σ ⊕ σ => 0) (MvPolynomial.X i))
    rw [MvPolynomial.aeval_X,map_zero,hX]
  apply le_antisymm
  · intro r hr
    have e : aug k σ r = 0 := hr
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q r = 0
    rw [h,AlgHom.comp_apply,e,map_zero]
  · rw [variableIdeal,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact MvPolynomial.aeval_X _ _

theorem coordinate_ideal :
    Ideal.map (coordinates k σ).toRingHom (totalIdeal k (A k σ)) = variableIdeal k σ := by
  have h : Ideal.comap (coordinates k σ).toRingHom (variableIdeal k σ) =
      totalIdeal k (A k σ) := by
    rw [← ker_aug, RingHom.comap_ker]
    change RingHom.ker (((aug k σ).comp (coordinates k σ)).restrictScalars k).toRingHom = _
    rw [collapse_coordinates]
    rfl
  rw [← h]
  exact Ideal.map_comap_of_surjective _ (tripleEquiv k σ).surjective _

scoped instance tripleRing : CommRing (T k σ) := Algebra.TensorProduct.instCommRing
abbrev TJ (n : ℕ) := T k σ ⧸ totalIdeal k (A k σ) ^ (n+1)
scoped instance tripleJetRing (n : ℕ) : CommRing (TJ k σ n) :=
  @Ideal.Quotient.commRing (T k σ) (tripleRing k σ) _
abbrev DJ (n : ℕ) := D k σ ⧸ variableIdeal k σ ^ (n+1)
scoped instance coordJetRing (n : ℕ) : CommRing (DJ k σ n) :=
  Ideal.Quotient.commRing (variableIdeal k σ ^ (n+1))

def jetEquiv (n : ℕ) : TJ k σ n ≃+* DJ k σ n :=
  Ideal.quotientEquiv _ _ (tripleEquiv k σ).toRingEquiv (by
    rw [Ideal.map_pow]
    exact congrArg (fun I : Ideal (D k σ) => I ^ (n+1)) (coordinate_ideal k σ).symm)

theorem jet_repr (n : ℕ) (z : T k σ) :
    jetEquiv k σ n (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ (coordinates k σ z) := rfl

theorem jet01 (n : ℕ) (i : σ) :
    jetEquiv k σ n (Ideal.Quotient.mk _ (step01 k σ i)) =
      Ideal.Quotient.mk _ (X (Sum.inl i)) := by
  rw [jet_repr,coord_step01]

theorem jet12 (n : ℕ) (i : σ) :
    jetEquiv k σ n (Ideal.Quotient.mk _ (step12 k σ i)) =
      Ideal.Quotient.mk _ (X (Sum.inr i)) := by
  rw [jet_repr,coord_step12]

end
end GLCJet.TripleCoordinates
