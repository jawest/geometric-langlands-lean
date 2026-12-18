import GLCSpectralTestIntersection

/-! # The regular module, the residue field and the Laurent module -/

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

theorem persistent_class (hd : ∀ x, C.δ x = 0) {x : V} (hx : x ∈ C.gr i)
    (hp : ∀ n : ℕ, (C.T ^ n) x ≠ 0) :
    ∃ a : H C i, onH (eta C) i a ≠ 0 := by
  obtain ⟨z,hz⟩ := realize _ hx (hd x)
  refine ⟨cls _ z,fun h => ?_⟩
  obtain ⟨n,hn⟩ := (eta_kernel C _).mp h
  obtain ⟨y,_,hy⟩ := (powerH_zero _ _ _).mp hn
  rw [hz,hd] at hy
  exact hp n hy.symm

theorem fails_counit {j : ℤ} (h : ∃ a : H C j, onH (eta C) j a ≠ 0) :
    ¬ QuasiIso (induced (counit C)) := by
  obtain ⟨a,ha⟩ := h
  intro e
  exact ha ((eta_kernel C _).mpr ((counit_iff C).mp e j a))

theorem no_division (hd : ∀ x, C.δ x = 0) {x : V} (hx : x ∈ C.gr (i+2))
    (h : ∀ y, C.T y ≠ x) : ¬ Periodic C := by
  intro hp
  obtain ⟨z,hz⟩ := realize _ hx (hd x)
  obtain ⟨b,hb⟩ := (hp i).2 (cls C z)
  obtain ⟨w,rfl⟩ := cls_surjective _ i b
  change powerH C 1 (cls C w) = cls C z at hb
  rw [powerH_cls,cls_eq] at hb
  obtain ⟨a,_,e⟩ := hb
  rw [hd,zero_add,read_power,pow_one,hz] at e
  exact h _ e

variable (k : Type u) [Field k]

theorem regular_tests :
    ¬ QuasiIso (induced (counit (regular k))) ∧ ¬ QuasiIso (induced (eta (regular k))) := by
  have hu : (1 : k[X]) ∈ (regular k).gr 0 := by simpa using variable_degree k 0
  constructor
  · apply fails_counit _ (j := 0)
    apply persistent_class _ (fun _ => rfl) hu
    intro n
    have e := regular_action k (Polynomial.X ^ n) 1
    rw [map_pow,action_X,mul_one] at e
    exact e.symm ▸ pow_ne_zero n Polynomial.X_ne_zero
  · rw [eta_iff_periodic]
    apply no_division _ (i := -2) (x := 1) (fun _ => rfl) (by simpa)
    intro p e
    change Polynomial.X * p = 1 at e
    have a := congrArg (fun f : k[X] => f.coeff 0) e
    simp at a

theorem residue_tests :
    QuasiIso (induced (counit (residueField k))) ∧ ¬ QuasiIso (induced (eta (residueField k))) := by
  obtain ⟨a,ha,_⟩ := field_class k
  exact ⟨field_qis _,fun e => ha ((intersection_iff _).mp ⟨field_qis _,e⟩ _ a)⟩

theorem laurent_periodic : Periodic (laurent k) := by
  apply periodic_of_strict
  · intro a b e
    change T 1 * a = T 1 * b at e
    have eq := congrArg (fun x : LP k => T (-1) * x) e
    simpa only [← mul_assoc,(inverse_degree k).2.2,one_mul] using eq
  · intro j y hy
    refine ⟨T (-1) * y,?_,?_⟩
    · have h := weight_mul k (inverse_degree k).1 (show y ∈ weight k (j+2) from hy)
      rwa [show -2+(j+2) = j by omega] at h
    · change T 1 * (T (-1) * y) = y
      rw [← mul_assoc,(inverse_degree k).2.1,one_mul]

theorem laurent_tests :
    ¬ QuasiIso (induced (counit (laurent k))) ∧ QuasiIso (induced (eta (laurent k))) := by
  have e := (eta_iff_periodic _).mpr (laurent_periodic k)
  refine ⟨fun h => ?_,e⟩
  have hu : (1 : LP k) ∈ (laurent k).gr 0 := by
    change (1 : LP k) ∈ weight k 0
    simpa using power_weight k 0
  obtain ⟨z,hz⟩ := realize _ hu rfl
  obtain ⟨a,_,da⟩ := (cls_zero _ _).mp ((intersection_iff _).mp ⟨h,e⟩ 0 (cls _ z))
  exact zero_ne_one (da.trans hz)

end
end GLCSpectral.Koszul.Telescope
