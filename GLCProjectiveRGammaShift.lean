import GLCProjectiveRGammaCycles
import GLCProjectiveCohomologyAcyclic

/-! Dimension shifting in Sheaf.H. Exact bounded-below complexes of Γ-acyclic sheaves have Γ-acyclic cycles. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.RGamma
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

open TopologicalSpace Cohomology CochainComplex
variable {X : TopCat.{u}} {K L : CochainComplex (Ab X) ℤ}

open Abelian
variable {S : ShortComplex (Ab X)} (h : S.ShortExact)
include h

theorem quotient_acyclic (a : Acyclic S.X₁) (b : Acyclic S.X₂) : Acyclic S.X₃ := by
  intro n
  have hz (x : H S.X₃ (n+1)) : x = 0 := by
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ (integers X) h x rfl ((a (n+1)).elim _ _)
    rw [(b n).elim y 0, Ext.zero_comp]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem middle_acyclic (a : Acyclic S.X₁) (c : Acyclic S.X₃) : Acyclic S.X₂ := by
  intro n
  have hz (x : H S.X₂ (n+1)) : x = 0 := by
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂ (integers X) h x ((c n).elim _ _)
    rw [(a n).elim y 0, Ext.zero_comp]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem onto_global (a : Acyclic S.X₁) (x : Cohomology.Global S.X₃) :
    ∃ y : Cohomology.Global S.X₂, app S.g ⊤ y = x :=
  (connecting_zero h x).mp ((a 0).elim _ _)

omit h
def Good (K : CochainComplex (Ab X) ℤ) : Prop := ∀ i, Acyclic (K.X i)

theorem cycles_acyclic (b : ℤ) [K.IsStrictlyGE b] (a : Good K) (e : K.Acyclic) (i : ℤ) :
    Acyclic (K.cycles i) := by
  have start (j : ℤ) (hj : j < b) : Acyclic (K.cycles j) := by
    haveI := (cycles_zero K j (K.isZero_of_isStrictlyGE b j hj)).injective
    exact inj_vanish _
  have step (j : ℤ) (h : Acyclic (K.cycles j)) : Acyclic (K.cycles (j+1)) :=
    quotient_acyclic (cycle_exact K j (e _)) h (a j)
  by_cases hi : i < b
  · exact start i hi
  · have p (n : ℕ) : Acyclic (K.cycles (b - 1 + (n : ℤ))) := by
      induction n with
      | zero => exact start _ (by omega)
      | succ n ih =>
        rw [Nat.cast_succ, ← add_assoc]
        exact step _ ih
    convert p (i - b + 1).toNat using 2
    omega

end
end GLC1.ProjectiveLine.Cartier.RGamma
