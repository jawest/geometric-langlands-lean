import GLCSpectralTelFiber

/-! # The closed fiber at B is quasi-isomorphic to the shifted principal parts -/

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

open Finsupp
variable (k : Type u) [Field k]

theorem fiber_qis : QuasiIso (induced (fiberMap k)) := by
  apply strict_qis
  · rintro j _ ⟨a,ha,rfl⟩ _
    obtain ⟨y,hy,rfl⟩ := stamp_surj k a ha
    refine ⟨((y,0),0),(closed_grade _ _ _ _).mpr
      ⟨⟨hy,Submodule.zero_mem _⟩,Submodule.zero_mem _⟩,?_,0,Submodule.zero_mem _,?_⟩
    · rw [regular_d,map_zero,single_zero,add_zero,neg_zero]; rfl
    · rw [map_zero,zero_add]; rfl
  · rintro j ⟨⟨y,x⟩,b⟩ hy hc ⟨a,_,ha⟩
    obtain ⟨rfl,rfl⟩ := fiber_cycle k y x b hc
    have hym := ((closed_grade _ _ _ _).mp hy).1.1
    change -(0:Parts k) = residue k (stamp k y) at ha
    obtain ⟨p,hp⟩ := (residue_zero k _).mp (ha.symm.trans neg_zero)
    have hpm : p ∈ (regular k).gr (j-1) := reflect_degree k p (by rw [hp]; exact stamp_degree k _ hym)
    obtain ⟨z,hz⟩ := stamp_exact k (y - single 0 p) (by rw [map_sub,stamp_zero,hp,sub_self])
    have hzm : z ∈ pieces (regular k) (j-1) := by
      apply gap_reflect
      rw [hz]
      exact Submodule.sub_mem _ hym (piece_single _ _ (by simpa))
    refine ⟨((0,-z),-p),(closed_grade _ _ _ _).mpr
      ⟨⟨Submodule.zero_mem _,Submodule.neg_mem _ hzm⟩,Submodule.neg_mem _ hpm⟩,?_⟩
    rw [regular_d,map_neg,hz,single_neg,← neg_add,neg_neg,sub_add_cancel]

/-- Nonzero classes of the actual closed fiber, with their image and cohomological degree. -/
theorem pole_class (n : ℕ) (hn : 0 < n) :
    ∃ z : Z (closed (regular k)) (1 - 2*(n:ℤ)),
      (fiberMap k).f (readZ _ z) = residue k (T (-(n:ℤ))) ∧ cls _ z ≠ 0 := by
  have h : ((single n (1 : k[X]),0),0) ∈ (closed (regular k)).gr (1 - 2*(n:ℤ)) := by
    refine (closed_grade _ _ _ _).mpr
      ⟨⟨piece_single _ _ ?_,Submodule.zero_mem _⟩,Submodule.zero_mem _⟩
    rw [show 1-2*(n:ℤ)-1+2*n = 2*((0:ℕ):ℤ) by omega]
    simpa only [pow_zero] using variable_degree k 0
  obtain ⟨z,hz⟩ := realize _ h (by rw [regular_d,map_zero,single_zero,add_zero,neg_zero]; rfl)
  have e : (fiberMap k).f (readZ _ z) = residue k (T (-(n:ℤ))) := by
    rw [hz]
    change residue k (stamp k (single n 1)) = _
    rw [stamp_single,map_one,one_mul]
  refine ⟨z,e,fun he => negative k (-(n:ℤ)) (by omega) ?_⟩
  obtain ⟨a,_,ha⟩ := (cls_zero _ _).mp he
  rw [← e,← ha,(fiberMap k).chain]
  exact neg_zero

end
end GLCSpectral.Koszul.Telescope
