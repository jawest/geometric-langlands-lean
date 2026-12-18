import GLCSpectralTestExamples

/-! # A finite direct sum with both a surviving class and a nonzero kernel class -/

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

/-- The strict binary direct sum L ⊕ k[t]/(t), on the product of the ambient spaces. -/
def mixed : Data k (LP k × k) where
  gr j := ((laurent k).gr j).prod ((residueField k).gr j)
  T := (laurent k).T.prodMap (residueField k).T
  δ := 0
  up _ _ _ := Submodule.zero_mem _
  two j _ h := ⟨(laurent k).two j _ h.1,(residueField k).two j _ h.2⟩
  sq _ := rfl
  commute _ := (map_zero _).symm

theorem mixed_survives : ∃ a : H (mixed k) 0, onH (eta (mixed k)) 0 a ≠ 0 := by
  have hu : (1 : LP k) ∈ weight k 0 := by simpa using power_weight k 0
  refine persistent_class _ (fun _ => rfl) (x := (1,0)) ⟨hu,Submodule.zero_mem _⟩ ?_
  intro n
  have e : (((mixed k).T ^ n) (1,0)).1 = T (n:ℤ) := by
    induction n with
    | zero => rw [pow_zero,Nat.cast_zero,T_zero];rfl
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply]
      change T 1 * (((mixed k).T ^ n) (1,0)).1 = _
      rw [ih,← T_add,Nat.cast_succ,add_comm]
  intro h
  rw [h] at e
  have a := congrArg (fun p : LP k => p (n:ℤ)) e
  change (0:k) = (T (n:ℤ) : LP k) (n:ℤ) at a
  simp at a

theorem mixed_dies : ∃ b : H (mixed k) 0, b ≠ 0 ∧
    powerH (mixed k) 1 b = 0 ∧ onH (eta (mixed k)) 0 b = 0 := by
  have h : ((0,1) : LP k × k) ∈ (mixed k).gr 0 :=
    ⟨Submodule.zero_mem _,show (1:k) ∈ (residueField k).gr 0 by simp [residueField]⟩
  obtain ⟨z,hz⟩ := realize _ h rfl
  have he : powerH (mixed k) 1 (cls _ z) = 0 := by
    rw [powerH_zero,hz,pow_one]
    exact ⟨0,Submodule.zero_mem _,Prod.ext (mul_zero _).symm rfl⟩
  refine ⟨cls _ z,?_,he,(eta_kernel _ _).mpr ⟨1,he⟩⟩
  intro e
  obtain ⟨x,_,dx⟩ := (cls_zero _ _).mp e
  exact zero_ne_one (congrArg Prod.snd (dx.trans hz))

theorem mixed_tests :
    ¬ QuasiIso (induced (counit (mixed k))) ∧ ¬ QuasiIso (induced (eta (mixed k))) := by
  refine ⟨fails_counit _ (mixed_survives k),fun h => ?_⟩
  obtain ⟨b,hb,_,e⟩ := mixed_dies k
  exact hb (((qis_onH _ _).mp h 0).1 (e.trans (map_zero _).symm))

end
end GLCSpectral.Koszul.Telescope
