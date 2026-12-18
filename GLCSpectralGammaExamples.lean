import GLCSpectralGammaPoles

/-! # Free and t-annihilated modules distinguish the two torsion quantifiers -/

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

theorem regular_pole (m : ℕ) :
    ∃ a : H (supportFiber (regular k)) (1 - 2*((m+1:ℕ):ℤ)),
      powerH (supportFiber (regular k)) m a ≠ 0 ∧
      powerH (supportFiber (regular k)) (m+1) a = 0 := by
  refine @exact_pole k _ k[X] _ _ (ambient (regular k)) (tower (regular k))
    (regular k) (fun _ _ => rfl) (fun _ => rfl) ?_ 1 ?_ ?_ m
  · intro p q hp
    exact mul_left_cancel₀ Polynomial.X_ne_zero (show Polynomial.X * p = Polynomial.X * q from hp)
  · simpa using variable_degree k 0
  · intro p e
    change Polynomial.X * p = 1 at e
    have h := congrArg (fun f : k[X] => f.coeff 0) e
    simp at h

def residueField : Data k k where
  gr j := if j = 0 then ⊤ else ⊥
  δ := 0
  T := 0
  up _ _ _ := Submodule.zero_mem _
  two _ _ _ := Submodule.zero_mem _
  sq _ := rfl
  commute _ := rfl

theorem field_torsion : PowerTorsion (residueField k) := by
  intro j x _ _
  exact ⟨1,0,Submodule.zero_mem _,by rw [pow_one]; rfl⟩

theorem field_qis : QuasiIso (induced (counit (residueField k))) :=
  supported_qis _ (field_torsion k)

theorem field_class : ∃ a : H (residueField k) 0, a ≠ 0 ∧ powerH (residueField k) 1 a = 0 := by
  have e : (1:k) ∈ (residueField k).gr 0 := by simp [residueField]
  obtain ⟨z,hz⟩ := realize _ e rfl
  refine ⟨cls _ z,?_,?_⟩
  · intro h
    obtain ⟨x,_,hx⟩ := (cls_zero _ _).mp h
    exact zero_ne_one (hx.trans hz)
  · rw [powerH_zero,pow_one]
    exact ⟨0,Submodule.zero_mem _,rfl⟩

end
end GLCSpectral.Koszul.Telescope
