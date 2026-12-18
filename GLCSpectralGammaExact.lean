import GLCSpectralGammaExamples

/-! # Cohomology exactness of the three consecutive arrows of the localization triangle -/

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

variable {A : Data k V} {B : Data k W} (f : Morph A B)

theorem exact_at_source (z : Z A i) :
    cls B (mapZ f z) = 0 ↔
      ∃ w : Z (fiber f) i, cls A (mapZ (forgetFiber f) w) = cls A z := by
  rw [cls_zero,read_map]
  constructor
  · rintro ⟨a,ha,da⟩
    obtain ⟨w,hw⟩ := realize (fiber f)
      ((fiber_grade _ _ _).mpr ⟨Submodule.neg_mem _ ha,read_degree _ z⟩)
      (by rw [fiber_d,map_neg,da,neg_add_cancel,neg_zero,read_closed]; rfl)
    refine ⟨w,congrArg (cls A) (read_injective _ _ ?_)⟩
    rw [read_map,hw]; rfl
  · rintro ⟨w,hw⟩
    obtain ⟨a,ha,da⟩ := (cls_eq _ _ _).mp hw
    have h := (fiber_grade _ _ _).mp (read_degree _ w)
    have d := (fiber_closed f _ _ (read_closed _ w)).1
    rw [read_map] at da
    refine ⟨f.f a - (readZ _ w).1,Submodule.sub_mem _ (f.degree _ _ ha) h.1,?_⟩
    rw [map_sub,← f.chain,← da,map_add,sub_eq_add_neg]
    exact congrArg (f.f (A.δ a) + ·) (neg_eq_of_add_eq_zero_right d)

theorem exact_at_fiber (w : Z (fiber f) i) :
    cls A (mapZ (forgetFiber f) w) = 0 ↔
      ∃ z : Z (desuspend B) i, cls (fiber f) (mapZ (enterFiber f) z) = cls (fiber f) w := by
  rw [cls_zero,read_map]
  constructor
  · rintro ⟨a,ha,da⟩
    have h := (fiber_grade _ _ _).mp (read_degree _ w)
    have d := (fiber_closed f _ _ (read_closed _ w)).1
    have u : (readZ _ w).1 + f.f a ∈ (desuspend B).gr i :=
      Submodule.add_mem _ h.1 (f.degree _ _ ha)
    obtain ⟨z,hz⟩ := realize _ u (by
      change -(B.δ _) = 0
      rw [map_add,← f.chain,da,neg_eq_zero]; exact d)
    refine ⟨z,(cls_eq _ _ _).mpr ⟨(0,a),(fiber_grade _ _ _).mpr ⟨Submodule.zero_mem _,ha⟩,?_⟩⟩
    rw [fiber_d,map_zero,zero_add,da,read_map,hz]
    change (-f.f a + ((readZ _ w).1 + f.f a),(readZ _ w).2 + 0) = _
    rw [add_comm (readZ _ w).1,neg_add_cancel_left,add_zero]
  · rintro ⟨z,hz⟩
    obtain ⟨⟨y,x⟩,h,e⟩ := (cls_eq _ _ _).mp hz
    refine ⟨x,((fiber_grade _ _ _).mp h).2,?_⟩
    rw [fiber_d,read_map] at e
    exact (add_zero _).symm.trans (congrArg Prod.snd e)

theorem exact_at_shift (z : Z (desuspend B) i) :
    cls (fiber f) (mapZ (enterFiber f) z) = 0 ↔
      ∃ w : Z (desuspend A) i, cls (desuspend B) (mapZ (downMap f) w) =
        cls (desuspend B) z := by
  rw [cls_zero,read_map]
  constructor
  · rintro ⟨⟨y,x⟩,h,e⟩
    rw [fiber_d] at e
    have d : A.δ x = 0 := congrArg Prod.snd e
    have hh := (fiber_grade _ _ _).mp h
    have u : -x ∈ (desuspend A).gr i := Submodule.neg_mem _ hh.2
    obtain ⟨w,hw⟩ := realize _ u (by change -(A.δ (-x)) = 0; rw [map_neg,d,neg_zero,neg_zero])
    refine ⟨w,(cls_eq _ _ _).mpr ⟨y,hh.1,?_⟩⟩
    rw [read_map,hw]
    change -B.δ y + f.f (-x) = _
    rw [map_neg,← neg_add]
    exact congrArg Prod.fst e
  · rintro ⟨w,hw⟩
    obtain ⟨y,hy,dy⟩ := (cls_eq _ _ _).mp hw
    rw [read_map] at dy
    refine ⟨(y,-readZ _ w),(fiber_grade _ _ _).mpr
      ⟨hy,Submodule.neg_mem _ (read_degree _ w)⟩,?_⟩
    rw [fiber_d,map_neg,map_neg,neg_add,neg_neg]
    exact Prod.ext dy (read_closed _ w)

end
end GLCSpectral.Koszul.Telescope
