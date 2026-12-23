import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.Homotopy

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex
namespace GLCFaceExtendHomotopy
universe u v
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable {V : Type u} [Category.{v} V] [Preadditive V] [HasZeroObject V]
local notation "le" => ComplexShape.embeddingUpIntLE 0
variable {C D : ChainComplex V ℕ} {f g : C ⟶ D} (h : Homotopy f g)

theorem le_neg (n : ℕ) : (le).f n = -(n : ℤ) := by
  change 0-(n : ℤ) = -(n : ℤ)
  simp

theorem mul_nat (i : ℤ) (hi : i≤0) : -(↑((-i).toNat) : ℤ)=i := by
  have := Int.toNat_of_nonneg (show 0≤-i by omega)
  omega

def component (i j : ℤ) : (C.extend le).X i ⟶ (D.extend le).X j :=
  if hi : i≤0 then
    if hj : j≤0 then
      (C.extendXIso le ((le_neg _).trans (mul_nat i hi))).hom ≫
        h.hom (-i).toNat (-j).toNat ≫
          (D.extendXIso le ((le_neg _).trans (mul_nat j hj))).inv
    else 0
  else 0

theorem component_neg (n m : ℕ) :
    component h (-(n : ℤ)) (-(m : ℤ)) =
      (C.extendXIso le (le_neg n)).hom ≫ h.hom n m ≫ (D.extendXIso le (le_neg m)).inv := by
  unfold component
  simp only [neg_nonpos.mpr, Int.natCast_nonneg, dif_pos, neg_neg, Int.toNat_natCast]
  cases n <;> cases m <;> rfl

theorem unsupported (i : ℤ) (hi : 0<i) : IsZero ((C.extend le).X i) := by
  apply C.isZero_extend_X le i
  intro n
  rw [le_neg]
  omega

theorem component_zero (i j : ℤ) (hij : ¬ (ComplexShape.up ℤ).Rel j i) :
    component h i j = 0 := by
  by_cases hi : i≤0
  · by_cases hj : j≤0
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i=-(n : ℤ) := ⟨(-i).toNat,(mul_nat i hi).symm⟩
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, j=-(m : ℤ) := ⟨(-j).toNat,(mul_nat j hj).symm⟩
      have hh : ¬ (ComplexShape.down ℕ).Rel m n := by
        change ¬ n+1=m
        change ¬ -(m : ℤ)+1=-(n : ℤ) at hij
        omega
      rw [component_neg, h.zero _ _ hh, zero_comp, comp_zero]
    · unfold component
      simp only [dif_pos hi, dif_neg hj]
  · unfold component
    simp only [dif_neg hi]

def extendHomotopy : Homotopy (extendMap f le) (extendMap g le) where
  hom := component h
  zero := component_zero h
  comm i := by
    by_cases hi : i≤0
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i=-(n : ℤ) := ⟨(-i).toNat,(mul_nat i hi).symm⟩
      cases n with
      | zero =>
        have hp : (ComplexShape.up ℤ).Rel (-(↑(1 : ℕ) : ℤ)) (-(↑(0 : ℕ) : ℤ)) := by decide
        have hn : (ComplexShape.up ℤ).Rel (-(↑(0 : ℕ) : ℤ)) 1 := by decide
        rw [prevD_eq _ hp, dNext_eq _ hn,
          component_neg h 0 1, extend_d_eq D le (le_neg 1) (le_neg 0),
          extendMap_f f le (le_neg 0), extendMap_f g le (le_neg 0)]
        have hz : (C.extend le).d (-(↑(0 : ℕ) : ℤ)) 1 = 0 :=
          (unsupported (C := C) 1 (by decide)).eq_of_tgt _ _
        rw [hz, zero_comp, zero_add]
        have hc := h.comm 0
        rw [Homotopy.dNext_zero_chainComplex, zero_add, Homotopy.prevD_chainComplex] at hc
        rw [hc]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, add_comp, comp_add]
      | succ n =>
        have hp : (ComplexShape.up ℤ).Rel (-(↑(n+1+1) : ℤ)) (-(↑(n+1) : ℤ)) := by
          change -(↑(n+1+1) : ℤ)+1=-(↑(n+1) : ℤ); omega
        have hn : (ComplexShape.up ℤ).Rel (-(↑(n+1) : ℤ)) (-(n : ℤ)) := by
          change -(↑(n+1) : ℤ)+1=-(n : ℤ); omega
        rw [prevD_eq _ hp, dNext_eq _ hn,
          component_neg h n (n+1), component_neg h (n+1) (n+1+1),
          extend_d_eq C le (le_neg (n+1)) (le_neg n),
          extend_d_eq D le (le_neg (n+1+1)) (le_neg (n+1)),
          extendMap_f f le (le_neg (n+1)), extendMap_f g le (le_neg (n+1))]
        have hc := h.comm (n+1)
        rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at hc
        rw [hc]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, add_comp, comp_add]
    · exact (unsupported (C := C) i (by omega)).eq_of_src _ _

def extendEquiv (e : HomotopyEquiv C D) : HomotopyEquiv (C.extend le) (D.extend le) where
  hom := extendMap e.hom le
  inv := extendMap e.inv le
  homotopyHomInvId := by
    simpa only [extendMap_comp, extendMap_id] using extendHomotopy e.homotopyHomInvId
  homotopyInvHomId := by
    simpa only [extendMap_comp, extendMap_id] using extendHomotopy e.homotopyInvHomId

end
end GLCFaceExtendHomotopy
