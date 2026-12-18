import GLCSpectralGammaCone

/-! # The period powers on actual cohomology and the torsion criterion -/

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

variable (C : Data k V)

theorem power_degree (n : ℕ) {x : V} (hx : x ∈ C.gr i) :
    (C.T ^ n) x ∈ C.gr (i + 2*n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,show i + 2*((n+1:ℕ):ℤ) = i + 2*n + 2 by omega]
    exact C.two _ _ ih

theorem power_d (n : ℕ) (x : V) : C.δ ((C.T ^ n) x) = (C.T ^ n) (C.δ x) := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,C.commute,ih]

theorem power_map {B : Data k W} (f : Morph C B) (n : ℕ) (x : V) :
    f.f ((C.T ^ n) x) = (B.T ^ n) (f.f x) := by
  have e := polynomial_linear f (Polynomial.X ^ n) x
  rwa [map_pow,map_pow,action_X,action_X] at e

/-- Elementwise t-power torsion of homogeneous cycles modulo boundaries. -/
def PowerTorsion : Prop := ∀ j, ∀ x ∈ C.gr j, C.δ x = 0 →
  ∃ n : ℕ, ∃ y ∈ C.gr (j+2*n-1), C.δ y = (C.T ^ n) x

def powerZ (n : ℕ) (z : Z C i) : Z C (i+2*n) :=
  Classical.choose (realize C (power_degree C n (read_degree C z))
    (by rw [power_d,read_closed,map_zero]))

theorem read_power (n : ℕ) (z : Z C i) : readZ C (powerZ C n z) = (C.T ^ n) (readZ C z) :=
  Classical.choose_spec (realize C (power_degree C n (read_degree C z))
    (by rw [power_d,read_closed,map_zero]))

theorem power_rep (n : ℕ) {z w : Z C i} (e : cls C z = cls C w) :
    cls C (powerZ C n z) = cls C (powerZ C n w) := by
  obtain ⟨a,ha,da⟩ := (cls_eq _ _ _).mp e
  apply (cls_eq _ _ _).mpr
  refine ⟨(C.T ^ n) a,?_,?_⟩
  · rw [show i+2*n-1 = i-1+2*n by omega]
    exact power_degree _ _ ha
  · rw [power_d,read_power,read_power,← map_add,da]

def powerH (n : ℕ) (a : H C i) : H C (i+2*n) :=
  cls C (powerZ C n (Function.surjInv (cls_surjective C i) a))

theorem powerH_cls (n : ℕ) (z : Z C i) :
    powerH C n (cls C z) = cls C (powerZ C n z) :=
  power_rep C n (Function.surjInv_eq (cls_surjective C i) _)

theorem powerH_zero (n : ℕ) (z : Z C i) :
    powerH C n (cls C z) = 0 ↔
    ∃ y ∈ C.gr (i+2*n-1), C.δ y = (C.T ^ n) (readZ C z) := by
  rw [powerH_cls,cls_zero,read_power]

theorem torsion_iff : PowerTorsion C ↔ ∀ j, ∀ a : H C j, ∃ n : ℕ, powerH C n a = 0 := by
  constructor
  · intro jh j a
    obtain ⟨z,rfl⟩ := cls_surjective C j a
    obtain ⟨n,hn⟩ := jh j _ (read_degree C z) (read_closed C z)
    exact ⟨n,(powerH_zero C n z).mpr hn⟩
  · intro h j x hx dx
    obtain ⟨z,rfl⟩ := realize C hx dx
    obtain ⟨n,hn⟩ := h j (cls C z)
    exact ⟨n,(powerH_zero C n z).mp hn⟩

end
end GLCSpectral.Koszul.Telescope
