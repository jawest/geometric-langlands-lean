import GLCSpectralTelCone

/-! # Exactness of the telescope presentation by clearing finitely many stages -/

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
variable (C : Data k V)

theorem collect_single (n r : ℕ) (v : V) :
    ∃ z : Stages V, single n v = gap C z + single (n+r) ((C.T ^ r) v) := by
  induction r with
  | zero => exact ⟨0,by rw [map_zero,zero_add,pow_zero]; rfl⟩
  | succ r ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z + single (n+r) ((C.T ^ r) v),?_⟩
    rw [hz,map_add,gap_single,add_assoc, pow_succ',Module.End.mul_apply]
    rw [← Nat.add_assoc,sub_add_cancel]

theorem collect (x : Stages V) :
    ∃ N : ℕ, ∀ m ≥ N, ∃ (z : Stages V) (a : V), x = gap C z + single m a := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0,fun _ _ => ⟨0,0,by simp⟩⟩
  | single n v =>
    refine ⟨n,fun m hm => ?_⟩
    obtain ⟨z,hz⟩ := collect_single C n (m-n) v
    exact ⟨z,_,by rwa [Nat.add_sub_of_le hm] at hz⟩
  | add x y hx hy =>
    obtain ⟨N,hN⟩ := hx
    obtain ⟨P,hP⟩ := hy
    refine ⟨max N P,fun m h => ?_⟩
    obtain ⟨u,a,hu⟩ := hN m (le_trans (le_max_left _ _) h)
    obtain ⟨v,b,hv⟩ := hP m (le_trans (le_max_right _ _) h)
    exact ⟨u+v,a+b,by rw [hu,hv,map_add,single_add,add_add_add_comm]⟩

theorem relation_exact (e : Stages V →ₗ[k] W) (he : ∀ z, e (gap C z) = 0)
    (ht : ∀ n v, e (single n v) = 0 → ∃ r : ℕ, (C.T ^ r) v = 0)
    (x : Stages V) (hx : e x = 0) : ∃ z, gap C z = x := by
  obtain ⟨N,hN⟩ := collect C x
  obtain ⟨u,v,h⟩ := hN N le_rfl
  rw [h,map_add,he,zero_add] at hx
  obtain ⟨r,hr⟩ := ht N v hx
  obtain ⟨w,hw⟩ := collect_single C N r v
  rw [hr,single_zero,add_zero] at hw
  exact ⟨u+w,by rw [map_add,h,hw]⟩

variable {C} {B : Data k W} (e : Morph (stages C) B) (he : ∀ z, e.f (gap C z) = 0)

def projection : Morph (tel C) B where
  f := e.f.comp (LinearMap.fst k _ _)
  degree j _ h := e.degree j _ h.1
  chain p := by
    change e.f (each C.δ p.1 + gap C p.2) = B.δ (e.f p.1)
    rw [map_add,he,add_zero]
    exact e.chain _
  linear p := e.linear p.1

/-- Exactness of the ungraded kernel suffices since the recurrence
for one minus the transition reflects degrees. -/
theorem projection_qis
    (hs : ∀ j, ∀ y ∈ B.gr j, ∃ x ∈ pieces C j, e.f x = y)
    (hk : ∀ x, e.f x = 0 → ∃ z, gap C z = x) :
    QuasiIso (induced (projection e he)) := by
  apply strict_qis
  · intro j y hy dy
    obtain ⟨x,hx,rfl⟩ := hs j y hy
    obtain ⟨z,hz⟩ := hk (each C.δ x) ((e.chain _).trans dy)
    have hd : each C.δ z = 0 := by
      apply gap_injective C
      rw [gap_d,hz,map_zero]
      exact (stages C).sq _
    have hg : z ∈ pieces C (j+1) := gap_reflect C _ (by rw [hz]; exact (stages C).up _ _ hx)
    refine ⟨(x,-z),⟨hx,Submodule.neg_mem _ hg⟩,?_,0,Submodule.zero_mem _,?_⟩
    · rw [tel_d,map_neg,hz,add_neg_cancel,map_neg,hd,neg_zero,neg_zero]; rfl
    · rw [map_zero,zero_add]; rfl
  · rintro j ⟨x,y⟩ hxy dxy ⟨a,ha,da⟩
    obtain ⟨b,hb,rfl⟩ := hs _ a ha
    change B.δ (e.f b) = e.f x at da
    obtain ⟨z,hz⟩ := hk (x - each C.δ b) (by rw [map_sub]; exact sub_eq_zero.mpr (da.symm.trans (e.chain b).symm))
    have hg : z ∈ pieces C j := by
      apply gap_reflect C
      rw [hz]
      apply Submodule.sub_mem _ hxy.1
      simpa only [sub_add_cancel] using (stages C).up _ _ hb
    refine ⟨(b,z),⟨hb,by rw [sub_add_cancel]; exact hg⟩,?_⟩
    rw [tel_d,hz,add_sub_cancel]
    refine Prod.ext rfl ?_
    change -each C.δ z = y
    apply gap_injective C
    have ht : each C.δ x + gap C y = 0 := congrArg Prod.fst dxy
    have hd : each C.δ (each C.δ b) = 0 := (stages C).sq _
    rw [map_neg,gap_d,hz,map_sub,hd,sub_zero]
    exact (neg_eq_of_add_eq_zero_right ht)

end
end GLCSpectral.Koszul.Telescope
