import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.Tactic.Ring

open TrivSqZeroExt
namespace GLCJet.TaylorSquare
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 512

abbrev Dual (A : Type v) := TrivSqZeroExt A A
abbrev Box (A : Type v) := Dual (Dual A)

variable {k : Type u} {A : Type v} {C : Type w}
  [CommRing k] [CommRing A] [CommRing C] [Algebra k A] [Algebra k C]

/-- Extend a polynomial value algebra map by its infinitesimal
derivative. The original algebra map acts on the coefficient of the
derivation, so this works equally after a preceding shift. -/
def derivEvaluation (f : A →ₐ[k] C) (d : Derivation k A A) : A →ₐ[k] Dual C where
  toFun a := ⟨f a, f (d a)⟩
  map_zero' := by
    apply TrivSqZeroExt.ext <;> simp
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp
  map_add' a b := by
    apply TrivSqZeroExt.ext <;> simp [map_add]
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · simp [fst_mul]
    · simp [snd_mul, op_smul_eq_smul, smul_eq_mul, d.leibniz, mul_comm]
  commutes' r := by
    apply TrivSqZeroExt.ext
    · change f (algebraMap k A r) = algebraMap k C r
      exact f.commutes r
    · change f (d (algebraMap k A r)) = 0
      rw [Derivation.map_algebraMap, map_zero]

theorem derivEvaluation_fst (f : A →ₐ[k] C) (d : Derivation k A A) (a : A) :
    (derivEvaluation f d a).fst = f a := rfl

theorem derivEvaluation_snd (f : A →ₐ[k] C) (d : Derivation k A A) (a : A) :
    (derivEvaluation f d a).snd = f (d a) := rfl

section Polynomial
variable (k) (σ : Type v)

abbrev P := MvPolynomial σ k

def first (i : σ) : P k σ →ₐ[k] Dual (P k σ) :=
  derivEvaluation (k := k) (A := P k σ) (C := P k σ) (AlgHom.id k (P k σ)) (MvPolynomial.pderiv i)

def both (i j : σ) : P k σ →ₐ[k] Box (P k σ) :=
  derivEvaluation (k := k) (A := P k σ) (C := Dual (P k σ)) (first k σ i) (MvPolynomial.pderiv j)

def origin : P k σ →ₐ[k] Box (P k σ) :=
  (inlAlgHom k (Dual (P k σ)) (Dual (P k σ))).comp (inlAlgHom k (P k σ) (P k σ))

def alongX (i : σ) : P k σ →ₐ[k] Box (P k σ) :=
  (inlAlgHom k (Dual (P k σ)) (Dual (P k σ))).comp (first k σ i)

def alongY (j : σ) : P k σ →ₐ[k] Box (P k σ) :=
  derivEvaluation (k := k) (A := P k σ) (C := Dual (P k σ)) (inlAlgHom k (P k σ) (P k σ)) (MvPolynomial.pderiv j)

theorem read_both (i j : σ) (p : P k σ) :
    (both k σ i j p).fst.fst = p ∧
    (both k σ i j p).fst.snd = MvPolynomial.pderiv i p ∧
    (both k σ i j p).snd.fst = MvPolynomial.pderiv j p ∧
    (both k σ i j p).snd.snd = MvPolynomial.pderiv i (MvPolynomial.pderiv j p) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem both_X [DecidableEq σ] (i j l : σ) :
    both k σ i j (MvPolynomial.X l) =
      ⟨⟨MvPolynomial.X l, if l=i then 1 else 0⟩, ⟨if l=j then 1 else 0, 0⟩⟩ := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := read_both k σ i j (MvPolynomial.X l)
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
  · exact h₀
  · rw [h₁, MvPolynomial.pderiv_X]
    simp [Pi.single_apply, eq_comm]
  · rw [h₂, MvPolynomial.pderiv_X]
    simp [Pi.single_apply, eq_comm]
  · rw [h₃, MvPolynomial.pderiv_X]
    by_cases h : l=j <;> simp [Pi.single_apply, h, eq_comm]

end Polynomial
end
end GLCJet.TaylorSquare
