import GLCJetDividedAction
import GLCEtaleDerivationExtension
import Mathlib.Algebra.MvPolynomial.Derivation

/-! Finite Taylor on a formally étale polynomial chart. No Laurent presentation is used. -/
namespace GLCJet.OneVariable
open Translation Finset
noncomputable section
universe v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1100
variable {k B : Type v} [CommRing k] [CommRing B] [Algebra k B]
variable {R : Type*} [CommRing R]

section
variable [Algebra ℚ B] (δ : Derivation k B B)

theorem coeff_const {b : B} (h : δ b = 0) (n : ℕ) : coeff δ (n+1) b = 0 := by
  have e : coeff δ (n+1) b = ((n:ℚ)+1)⁻¹ • δ (coeff δ n b) := rfl
  induction n with
  | zero => simp [coeff,iter,h]
  | succ n ih =>
    have z : coeff δ (n+1) b = 0 := ih rfl
    rw [e,z,map_zero,smul_zero]

def expansion (f : B →+* R) (n : ℕ) (s : R) (a : B) :=
  series n s (fun i => f (coeff δ i a))

theorem constant (f : B →+* R) (n : ℕ) (s : R) {b : B} (h : δ b = 0) :
    expansion δ f n s b = f b := by
  rw [expansion,series,sum_range_succ']
  simp only [coeff_const δ h,map_zero,smul_zero,sum_const_zero,zero_add,pow_zero,one_smul]
  rfl

def taylorHom (f : B →+* R) (n : ℕ) (s : R) (hs : s^(n+1) = 0) : B →+* R where
  toFun := expansion δ f n s
  map_zero' := (constant δ f n s (map_zero δ)).trans (map_zero f)
  map_one' := (constant δ f n s (Derivation.map_one_eq_zero δ)).trans (map_one f)
  map_add' a b := by
    have h (i : ℕ) : coeff δ i (a+b) = coeff δ i a + coeff δ i b :=
      iter_add δ.toLinearMap.toAddMonoidHom a b i
    simp only [expansion,series,h,map_add,smul_add,sum_add_distrib]
  map_mul' a b := by
    symm
    apply ordered_eval n hs
    intro i
    simpa only [map_sum,map_mul] using congrArg f (coeff_mul δ a b i)

theorem expansion_coord (f : B →+* R) (n : ℕ) (s : R) (hs : s^(n+1) = 0)
    {x : B} (hx : δ x = 1) : expansion δ f n s x = f x + s := by
  have h1 : coeff δ 1 x = 1 := by simp [coeff,iter,hx]
  have high (i : ℕ) : coeff δ (i+1+1) x = 0 := by
    induction i with
    | zero =>
      change ((1:ℚ)+1)⁻¹ • δ (coeff δ 1 x) = 0
      rw [h1,Derivation.map_one_eq_zero,smul_zero]
    | succ i ih =>
      change (((i+2:ℕ):ℚ)+1)⁻¹ • δ (coeff δ (i+1+1) x) = 0
      rw [ih,map_zero,smul_zero]
  cases n with
  | zero =>
    rw [pow_one] at hs
    simp [expansion,series,coeff,iter,hs]
  | succ n =>
    rw [expansion,series,sum_range_succ',sum_range_succ']
    simp only [high,h1,map_zero,smul_zero,sum_const_zero,zero_add,pow_zero,
      one_smul,pow_one,map_one,smul_eq_mul,mul_one]
    simp [coeff,iter,add_comm]

theorem expansion_mod (I : Ideal R) (f : B →+* R) (n : ℕ) {s : R} (hs : s ∈ I) (a : B) :
    Ideal.Quotient.mk I (expansion δ f n s a) = Ideal.Quotient.mk I (f a) := by
  rw [expansion,series,sum_range_succ']
  simp only [smul_eq_mul,map_add,map_sum,map_mul,map_pow,Ideal.Quotient.eq_zero_iff_mem.mpr hs,
    pow_succ,mul_zero,zero_mul,sum_const_zero,zero_add,pow_zero,one_mul]
  rfl
end

variable (k B)
local notation "P" => MvPolynomial (Fin 1) k
variable [Algebra (MvPolynomial (Fin 1) k) B] [IsScalarTower k (MvPolynomial (Fin 1) k) B]

def coord : B := algebraMap P B (MvPolynomial.X 0)

theorem chart_ext [Algebra.FormallyUnramified P B] (I : Ideal R) (hi : IsNilpotent I)
    (f g : B →+* R) (base : ∀ r, f (algebraMap k B r) = g (algebraMap k B r))
    (var : f (coord k B) = g (coord k B))
    (modI : ∀ b, Ideal.Quotient.mk I (f b) = Ideal.Quotient.mk I (g b)) : f = g := by
  have e : f.comp (algebraMap P B) = g.comp (algebraMap P B) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change f (algebraMap P B (algebraMap k P r)) = g (algebraMap P B (algebraMap k P r))
      rw [← IsScalarTower.algebraMap_apply k P B]
      exact base r
    · intro i
      rw [Subsingleton.elim i 0]
      exact var
  letI : Algebra P R := (g.comp (algebraMap P B)).toAlgebra
  let F : B →ₐ[P] R := { f with commutes' := fun r => RingHom.congr_fun e r }
  let G : B →ₐ[P] R := { g with commutes' := fun _ => rfl }
  have h : F = G := Algebra.FormallyUnramified.ext I hi modI
  exact congrArg AlgHom.toRingHom h

variable [Algebra.FormallyEtale (MvPolynomial (Fin 1) k) B]

def direction : Derivation k B B :=
  EtaleTensor.extendEtaleDerivation (MvPolynomial.mkDerivation k (fun _ : Fin 1 => (1:B)))

theorem direction_coord : direction k B (coord k B) = 1 :=
  (EtaleTensor.extendEtaleDerivation_apply
    (MvPolynomial.mkDerivation k (fun _ : Fin 1 => (1:B))) (MvPolynomial.X 0)).trans
      (MvPolynomial.mkDerivation_X k _ 0)

variable [Algebra ℚ B]

/-- The two maps agree on the base exactly and agree modulo I on the entire chart. -/
theorem endpoint (I : Ideal R) (n : ℕ) (hi : I^(n+1) = ⊥) (f g : B →+* R)
    (base : ∀ r, f (algebraMap k B r) = g (algebraMap k B r))
    (close : ∀ b, g b - f b ∈ I) (a : B) :
    g a = expansion (direction k B) f n (g (coord k B) - f (coord k B)) a := by
  let s := g (coord k B) - f (coord k B)
  have hs : s ∈ I := close _
  have z : s^(n+1) = 0 := Ideal.mem_bot.mp (hi ▸ Ideal.pow_mem_pow hs (n+1))
  let F := taylorHom (direction k B) f n s z
  have eq : g = F := by
    apply chart_ext k B I ⟨n+1,hi⟩
    · intro r
      exact (base r).symm.trans (constant (direction k B) f n s
        (Derivation.map_algebraMap (direction k B) r)).symm
    · change g (coord k B) = expansion (direction k B) f n s (coord k B)
      rw [expansion_coord _ f n s z (direction_coord k B)]
      unfold s
      abel
    · intro b
      exact (Ideal.Quotient.eq.mpr (close b)).trans
        (expansion_mod (direction k B) I f n hs b).symm
  exact RingHom.congr_fun eq a

end
end GLCJet.OneVariable
