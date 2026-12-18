import GLCSpectralTelExact

/-! # Principal parts as a graded quotient and their unbounded torsion -/

open CategoryTheory
open scoped Polynomial TensorProduct
open LaurentPolynomial
namespace GLCSpectral.Koszul.Telescope
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {i : ℤ}

variable (k : Type u) [Field k]

/-- The regular polynomial submodule of Laurent polynomials. -/
def polynomials : Submodule k[X] (LP k) := LinearMap.range (Algebra.linearMap k[X] (LP k))

abbrev Parts := LP k ⧸ polynomials k

scoped instance laurentTower : IsScalarTower k k[X] (LP k) :=
  IsScalarTower.of_algebraMap_eq fun a => (Polynomial.toLaurent_C a).symm

def residue : LP k →ₗ[k] Parts k := (polynomials k).mkQ.restrictScalars k

theorem residue_zero (a : LP k) :
    residue k a = 0 ↔ ∃ p : k[X], Polynomial.toLaurent p = a :=
  Submodule.Quotient.mk_eq_zero (polynomials k)

theorem residue_pow (m : ℕ) (a : LP k) :
    (Polynomial.X ^ m : k[X]) • residue k a = residue k (T m * a) := by
  change _ • (polynomials k).mkQ a = (polynomials k).mkQ _
  rw [← map_smul,Algebra.smul_def,algebraMap_X_pow]

theorem residue_shift (a : LP k) :
    (Polynomial.X : k[X]) • residue k a = residue k (T 1 * a) := by
  simpa using residue_pow k 1 a

theorem negative (n : ℤ) (hn : n < 0) : residue k (T n) ≠ 0 := by
  intro h
  obtain ⟨p,hp⟩ := (residue_zero k _).mp h
  have hm : n ∈ (Polynomial.toLaurent p).support := by
    rw [hp,Finsupp.mem_support_iff,T_apply,if_pos rfl]
    exact one_ne_zero
  rw [toLaurent_support,Finset.mem_map] at hm
  obtain ⟨m,_,e⟩ := hm
  change (m:ℤ) = n at e
  omega

theorem last_two :
    (Polynomial.X : k[X]) • residue k (T (-2)) = residue k (T (-1)) ∧
    residue k (T (-1)) ≠ 0 ∧ (Polynomial.X : k[X]) • residue k (T (-1)) = 0 := by
  refine ⟨by rw [residue_shift,← T_add]; rfl,negative k _ (by decide),?_⟩
  rw [residue_shift,← T_add,add_neg_cancel,T_zero,residue_zero]
  exact ⟨1,map_one _⟩

theorem torsion (q : Parts k) : ∃ m : ℕ, (Polynomial.X ^ m : k[X]) • q = 0 := by
  obtain ⟨a,rfl⟩ := (polynomials k).mkQ_surjective q
  obtain ⟨n,p,h⟩ := exists_T_pow a
  refine ⟨n,?_⟩
  change _ • residue k a = 0
  rw [residue_pow,residue_zero,mul_comm]
  exact ⟨p,h⟩

theorem unbounded (m : ℕ) :
    (Polynomial.X ^ m : k[X]) • residue k (T (-(m:ℤ)-1)) ≠ 0 := by
  rw [residue_pow,← T_add]
  exact negative k _ (by omega)

def principal : Data k (Parts k) where
  gr j := (weight k j).map (residue k)
  δ := 0
  T := ((Polynomial.X : k[X]) • (LinearMap.id : Module.End k[X] (Parts k))).restrictScalars k
  up _ _ _ := Submodule.zero_mem _
  two := by
    rintro j _ ⟨a,ha,rfl⟩
    exact ⟨a * T 1,weight_mul k ha (power_weight k 1),by
      rw [mul_comm]; exact (residue_shift k a).symm⟩
  sq _ := rfl
  commute x := (smul_zero (Polynomial.X : k[X])).symm

end
end GLCSpectral.Koszul.Telescope
