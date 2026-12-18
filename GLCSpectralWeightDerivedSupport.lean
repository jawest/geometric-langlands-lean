import GLCSpectralShiftAlias
import GLCSpectralWeightTransport

/-! # Derived support, arbitrary strict tails and invariance of the realized twist -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}

theorem zero_iff_acyclic (A : DG k) : IsZero ((qis k).Q.obj A) ↔ acyclic A.M := by
  constructor
  · intro hz j x hx dx
    let z : z0 (translatedDG j A) := ⟨x,(zdeg_iff j _).mpr ⟨hx,dx⟩⟩
    have e : (Submodule.Quotient.mk z : Hdeg j A) = 0 :=
      (shiftedFreeEquiv j (qis k).Q A).injective (hz.eq_of_tgt _ _)
    exact (bdeg_iff j z).mp ((Submodule.Quotient.mk_eq_zero _).mp e)
  · intro ha
    have h : qis k (startMap A) := by
      constructor
      · intro j y hy dy
        obtain ⟨t,ht,dt⟩ := ha j y hy dy
        exact ⟨0,Submodule.zero_mem _,map_zero _,t,ht,by rw [map_zero,add_zero,dt]⟩
      · intro j x _ _ _
        exact ⟨0,Submodule.zero_mem _,Subsingleton.elim _ _⟩
    exact (empty_zero k).of_iso (Localization.isoOfHom (qis k).Q (qis k) _ h).symm

theorem realized_iff (X : Family k) :
    Compact.{_,_,u} ((localCoaction k).obj (realize X)) ↔
      Compact.{_,_,u} ((localize k).obj X) := by
  let e := (localComparison k).app X
  exact ⟨compact_retract _ _ e.inv_hom_id,compact_retract _ _ e.hom_inv_id⟩

theorem twist_iff (X : Family k) (m : ℤ) :
    Compact.{_,_,u} ((localCoaction k).obj (realize ((move m).obj X))) ↔
      Compact.{_,_,u} ((localCoaction k).obj (realize X)) := by
  rw [realized_iff,realized_iff,move_localize,move_iff]

theorem coacted_support (A : Coacted k) :
    support ((localCoaction k).obj A) = {d | ¬acyclic (space A d).M} := by
  ext d
  exact not_congr (zero_iff_acyclic (space A d))

variable (k : Type u) [Field k]

abbrev disk := dgCone (𝟙 (regular k))

theorem disk_acyclic : acyclic (disk k).M := by
  apply cone_acyclic (𝟙 (regular k))
  constructor
  · intro j y hy dy
    exact ⟨y,hy,dy,0,Submodule.zero_mem _,by rw [map_zero,zero_add]; rfl⟩
  · intro _ _ _ _ h
    exact h

open Classical in
/-- The strict family has a nonzero cone differential at every omitted
weight. Its ordinary derived support can be any prescribed subset. -/
def profile (S : Set ℤ) : Family k := fun d => if d ∈ S then regular k else disk k

theorem profile_support (S : Set ℤ) : support ((localize k).obj (profile k S)) = S := by
  ext d
  change ¬IsZero ((qis k).Q.obj (profile k S d)) ↔ d ∈ S
  by_cases h : d ∈ S
  · rw [profile,if_pos h]
    exact iff_of_true (free_nonzero k) h
  · rw [profile,if_neg h]
    exact iff_of_false (not_not.mpr ((zero_iff_acyclic _).mpr (disk_acyclic k))) h

theorem profile_off (S : Set ℤ) {d : ℤ} (hd : d ∉ S) :
    ∃ x, (profile k S d).M.diff x ≠ 0 := by
  rw [profile,if_neg hd]
  exact ⟨(0,1),fun e => one_ne_zero (α := DualNumber k)
    (by simpa only [dA,LinearMap.zero_apply,zero_add] using
      (show dA k 0 + (1 : DualNumber k) = 0 from congrArg Prod.fst e))⟩

theorem profile_compact (S : Set ℤ) :
    Compact.{_,_,u} ((localize k).obj (profile k S)) ↔ S.Finite := by
  rw [compact_iff,profile_support]
  refine and_iff_left ?_
  intro d hd
  change Compact.{_,_,u} ((qis k).Q.obj (profile k S d))
  rw [profile,if_pos hd]
  exact (single_iff _ d).mp (single_free k d)

end
end GLCSpectral.Weight
