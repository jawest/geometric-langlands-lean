import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Category.Grp.EpiMono
import GLCProjectiveCohomologyFlasque
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.NoetherianSpace

/-! Surjectivity of the two-open difference lets us glue lifts across a union. -/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace GLC1.ProjectiveLine.Cohomology
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

variable {X : TopCat.{u}} {F G : Ab X} {U V W : Opens X}

abbrev res (F : Ab X) (e : V ≤ U) := F.val.map (homOfLE e).op
abbrev app (f : F ⟶ G) (V : Opens X) := f.val.app (op V)

theorem natural (f : F ⟶ G) (e : V ≤ U) (x : Sec F U) :
    res G e (app f U x) = app f V (res F e x) :=
  CategoryTheory.congr_fun (f.val.naturality (homOfLE e).op).symm x

theorem res_res (F : Ab X) (e : W ≤ V) (d : V ≤ U) (x : Sec F U) :
    res F e (res F d x) = res F (e.trans d) x := by
  unfold res
  rw [← ConcreteCategory.comp_apply, ← F.val.map_comp]
  rfl

def PairwiseLifts (F : Ab X) : Prop :=
  ∀ (U V : Opens X) (x : Sec F (U ⊓ V)), ∃ a : Sec F U, ∃ b : Sec F V,
    res F inf_le_left a - res F inf_le_right b = x

attribute [local instance] Types.instFunLike Types.instConcreteCategory in
theorem local_lifts (f : F ⟶ G) [Epi f] (U : Opens X) (s : Sec G U) (x : X) (hx : x ∈ U) :
    ∃ V : Opens X, x ∈ V ∧ ∃ e : V ≤ U, ∃ t : Sec F V, app f V t = res G e s := by
  have h : TopCat.Presheaf.IsLocallySurjective (X := X) f.val :=
    (Sheaf.isLocallySurjective_iff_epi' AddCommGrp.{u} f).mpr inferInstance
  obtain ⟨V, i, ⟨t, ht⟩, hV⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff f.val).mp h U s x hx
  exact ⟨V, hV, i.le, t, ht⟩

variable {S : ShortComplex (Ab X)}
theorem lift_kernel (h : S.ShortExact) (U : Opens X) (x : Sec S.X₂ U) (hx : app S.g U x = 0) :
    ∃ y : Sec S.X₁ U, app S.f U y = x := by
  let E := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrp.{u} ⋙
    (CategoryTheory.evaluation (Opens X)ᵒᵖ AddCommGrp.{u}).obj (op U)
  have he := h.exact.map_of_mono_of_preservesKernel E h.mono_f (by infer_instance)
  exact (ShortComplex.ab_exact_iff _).mp he x hx

theorem zero_apply (S : ShortComplex (Ab X)) (U : Opens X) (x : Sec S.X₁ U) :
    app S.g U (app S.f U x) = 0 :=
  congrArg (fun l : S.X₁ ⟶ S.X₃ => app l U x) S.zero

theorem adjust (h : S.ShortExact) (H : PairwiseLifts S.X₁)
    (u : U ≤ W) (v : V ≤ W) (s : Sec S.X₃ W)
    (a : Sec S.X₂ U) (ha : app S.g U a = res S.X₃ u s)
    (b : Sec S.X₂ V) (hb : app S.g V b = res S.X₃ v s) :
    ∃ a' : Sec S.X₂ U, ∃ b' : Sec S.X₂ V, app S.g U a' = res S.X₃ u s ∧
      app S.g V b' = res S.X₃ v s ∧ res S.X₂ inf_le_left a' = res S.X₂ inf_le_right b' := by
  obtain ⟨x, hx⟩ := lift_kernel h (U ⊓ V)
    (res S.X₂ inf_le_left a - res S.X₂ inf_le_right b) (by
      rw [map_sub, ← natural, ← natural, ha, hb, res_res, res_res, sub_self])
  obtain ⟨y, z, e⟩ := H U V x
  refine ⟨a - app S.f U y, b - app S.f V z, ?_, ?_, ?_⟩
  · rw [map_sub, ha, zero_apply, sub_zero]
  · rw [map_sub, hb, zero_apply, sub_zero]
  · rw [← e, map_sub, ← natural, ← natural] at hx
    rw [map_sub, map_sub]
    rw [← sub_eq_zero, sub_sub_sub_comm, hx, sub_self]

end
end GLC1.ProjectiveLine.Cohomology
