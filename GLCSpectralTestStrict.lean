import GLCSpectralTestSum

/-! # The acyclic intersection need not give a strict isomorphism of complexes -/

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

theorem eta_kills {C : Data k V} {x : V} (h : C.T x = 0) : (eta C).f x = 0 := by
  letI := ambient C
  letI := tower C
  have hi : Function.Injective (invert C).T := by
    simpa only [pow_one] using local_injective C (fun _ _ => rfl) 1
  apply hi
  rw [← (eta C).linear,h,map_zero,map_zero]

theorem eta_not_iso {C : Data k V} {x : V} (hx : x ∈ C.gr i)
    (ne : x ≠ 0) (h : C.T x = 0) : ¬ IsIso (induced (eta C)) := by
  intro e
  let f := (induced (eta C)).f i
  haveI : IsIso f :=
    (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℤ) i).map_isIso (induced (eta C))
  have hi := (ModuleCat.mono_iff_injective f).mp inferInstance
  let a : (complex C).X i := ⟨x,hx⟩
  have ha : f.hom a = 0 := Subtype.ext (eta_kills h)
  have eq : a = 0 := hi (ha.trans (map_zero f.hom).symm)
  exact ne (congrArg Subtype.val eq)

variable (k : Type u) [Field k]

abbrev disk := cone (ident (residueField k))

theorem disk_d (y x : k) : (disk k).δ (y,x) = (x,0) := by
  change ((0:k)+x,-(0:k)) = _
  rw [zero_add,neg_zero]

theorem disk_tests :
    QuasiIso (induced (counit (disk k))) ∧ QuasiIso (induced (eta (disk k))) ∧
    ¬ IsIso (induced (eta (disk k))) := by
  have ac : ∀ j, ∀ a : H (disk k) j, a = 0 := by
    intro j a
    obtain ⟨z,rfl⟩ := cls_surjective _ _ a
    apply (cls_zero _ _).mpr
    have h := read_degree _ z
    have d := read_closed _ z
    generalize readZ (disk k) z = v at h d ⊢
    obtain ⟨y,x⟩ := v
    rw [disk_d] at d
    have hx : x = 0 := congrArg Prod.fst d
    refine ⟨(0,y),⟨Submodule.zero_mem _,?_⟩,by rw [disk_d,hx]⟩
    rw [sub_add_cancel]
    exact h.1
  have ht := (intersection_iff (disk k)).mpr ac
  refine ⟨ht.1,ht.2,eta_not_iso (i := 0) (x := (1,0)) ?_ ?_ rfl⟩
  · exact ⟨show (1:k) ∈ (residueField k).gr 0 by simp [residueField],Submodule.zero_mem _⟩
  · exact fun e => one_ne_zero (congrArg Prod.fst e)

end
end GLCSpectral.Koszul.Telescope
