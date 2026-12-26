import GLCRelativeLoopColimit
import GLCLimitLines
import GLCIdemIndex

/-! One system, two distinct fates. Both test loops come from a
nonzero rational based class. In the retained coordinate we test the
sign of composition before and after taking the filtered colimit. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 150000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.RightLoop
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve ConeTrack Moore
variable {k : Type u} [Field k] {A X Y : Ch k}

namespace Sample
open FieldStages.Weights.Telescope.Compact (push push_id push_apply push_zero)
open FieldStages.Weights.Telescope.Compact.Example (source L line_good)
open FieldStages.Weights.Telescope.Idem (index action)

abbrev T := L ⊞ L
abbrev left : L ⟶ T := biprod.inl
abbrev right : L ⟶ T := biprod.inr
abbrev proj : T ⟶ L := biprod.fst
abbrev p := proj ≫ left
theorem idem : p ≫ p = p := by simp [p,proj,left]
abbrev D : ℕ ⥤ Ch ℚ := index ⋙ action p idem
abbrev u : 0 ⟶ (1 : ℕ) := homOfLE (by decide)
theorem next : D.map u = p := rfl

abbrev scalar := (normalizedFieldMappingH1Iso ℚ).toLinearEquiv
def sample (r : ℚ) : Loops source L :=
  (onto (A:=source) (X:=L) (scalar.symm r)).choose

theorem sample_class (r : ℚ) : scalar (cls (sample r)) = r :=
  (congrArg scalar (onto (A:=source) (X:=L) (scalar.symm r)).choose_spec).trans
    (scalar.apply_symm_apply _)

abbrev plus := send left (sample 1)
abbrev minus := send left (sample (-1))
abbrev lost := send right (sample 1)

theorem before : ¬ Based lost (unit source T) := by
  intro e
  have a := (based_iff _ _).mp e
  rw [unit_cls,send_cls] at a
  have b := congrArg (push 1 source (biprod.snd : T ⟶ L)).hom a
  rw [map_zero,push_apply,right,biprod.inr_snd,push_id] at b
  have c := sample_class 1
  change cls (sample 1) = 0 at b
  rw [b,map_zero] at c
  norm_num at c

theorem after : Based (send (D.map u) lost) (unit source _) := by
  rw [based_iff,unit_cls,send_cls,lost,send_cls,push_apply,next,p,right,proj,
    biprod.inr_fst_assoc,zero_comp,push_zero]

theorem stable {j : ℕ} (a : 0 ⟶ j) : left ≫ D.map a = left := by
  by_cases h : 0 = j
  · subst j
    rw [Subsingleton.elim a (𝟙 _),D.map_id]
    exact comp_id left
  have e : D.map a = p := by
    change (action p idem).map (index.map a) = p
    rw [show index.map a = FieldStages.Weights.Telescope.Idem.e from if_neg h]
    rfl
  rw [e,p,left,proj,biprod.inl_fst_assoc]

private theorem recover {V W : Ch ℚ} (f : L ⟶ V) (a : V ⟶ W) (b : W ⟶ L)
    (r s : ℚ) (h : f ≫ a ≫ b = 𝟙 L)
    (w : Based (send a (send f (sample r))) (send a (send f (sample s)))) : r = s := by
  have z := congrArg (push 1 source b).hom ((based_iff _ _).mp w)
  simp only [send_cls,push_apply,assoc,h,push_id,ModuleCat.hom_id,LinearMap.id_apply] at z
  exact (sample_class r).symm.trans ((congrArg scalar z).trans (sample_class s))

theorem retained {r s : ℚ}
    (e : Based (send (leg D 0) (send left (sample r))) (send (leg D 0) (send left (sample s)))) :
    r = s := by
  obtain ⟨j,a,w⟩ := (same D (line_good 0) (i:=0) (send left (sample r))
    (send left (sample s))).mp e
  exact recover left (D.map a) proj r s
    ((assoc _ _ _).symm.trans ((congrArg (· ≫ proj) (stable a)).trans biprod.inl_fst)) w

private theorem send_mid {X Y : Ch ℚ} (f : X ⟶ Y) {x y : Loops source X}
    (h : Triangle x (unit source X) y) : Triangle (send f x) (unit source Y) (send f y) := by
  have t := post_triangle f h
  rw [send_unit] at t
  exact t

theorem signed :
    ¬ Based (send (leg D 0) plus) (send (leg D 0) minus) ∧
    Triangle (send (leg D 0) minus) (unit source _) (send (leg D 0) plus) ∧
    Based (send (leg D 0) lost) (unit source _) := by
  refine ⟨fun e => (by norm_num : (1 : ℚ) ≠ -1) (retained e),?_,?_⟩
  · have c : Triangle (sample (-1)) (unit source L) (sample 1) := by
      rw [product,unit_cls]
      apply scalar.injective
      rw [map_add,sample_class,sample_class,map_zero]
      norm_num
    exact send_mid (leg D 0) (send_mid left c)
  exact (null_iff D (line_good 0) (i:=0) lost).mpr ⟨1,u,after⟩

end Sample

end GLCFoundations.FilteredField.RightLoop
