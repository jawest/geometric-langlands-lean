import GLCSpectralTestCriteria

/-! # Quasi-isomorphism invariance and the acyclic intersection of the outputs -/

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

theorem intersection_acyclic :
    QuasiIso (induced (counit C)) ∧ QuasiIso (induced (eta C)) ↔ (complex C).Acyclic := by
  rw [intersection_iff]
  constructor
  · intro h j
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    haveI : Subsingleton (H C j) := ⟨fun a b => (h j a).trans (h j b).symm⟩
    exact ModuleCat.isZero_of_subsingleton _
  · intro h j a
    have e := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (h j)
    exact congrArg (fun g : (complex C).homology j ⟶ (complex C).homology j => g.hom a)
      (e.eq_of_src (𝟙 _) 0)

variable {C} {B : Data k W} (f : Morph C B) (e : QuasiIso (induced f))

include e in
theorem periodic_invariant : Periodic C ↔ Periodic B := by
  refine ⟨?_,period_reflect _ f e⟩
  intro h j
  have hb := (qis_onH C f).mp e
  apply (Function.Bijective.of_comp_iff _ (hb j)).mp
  have a : periodH B j ∘ onH f j = onH f (j+2) ∘ periodH C j :=
    funext (fun x => (power_natural C f 1 x).symm)
  rw [a]
  exact (hb _).comp (h _)

include e in
theorem torsion_invariant : PowerTorsion C ↔ PowerTorsion B := by
  rw [torsion_iff,torsion_iff]
  have hb := (qis_onH C f).mp e
  constructor
  · intro h j a
    obtain ⟨b,rfl⟩ := (hb j).2 a
    obtain ⟨n,hn⟩ := h j b
    exact ⟨n,by rw [← power_natural,hn,map_zero]⟩
  · intro h j a
    obtain ⟨n,hn⟩ := h j (onH f j a)
    refine ⟨n,(hb _).1 ?_⟩
    rw [power_natural,hn,map_zero]

theorem outputs_acyclic (A : Data k V) (D : Data k W)
    (g : Morph (supportFiber A) (invert D)) (hg : QuasiIso (induced g)) :
    (complex (supportFiber A)).Acyclic ∧ (complex (invert D)).Acyclic := by
  rw [← intersection_acyclic,← intersection_acyclic,counit_iff_torsion,counit_iff_torsion,
    eta_iff_periodic,eta_iff_periodic]
  exact ⟨⟨canonical_torsion A,(periodic_invariant g hg).mpr (invert_periodic D)⟩,
    ⟨(torsion_invariant g hg).mp (canonical_torsion A),invert_periodic D⟩⟩

end
end GLCSpectral.Koszul.Telescope
