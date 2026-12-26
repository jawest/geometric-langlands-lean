import GLCHigherColimit
import GLCLimitLines
import GLCIdemIndex

/-! A rational surviving class and a different dying class in degree
two. The chosen generator corresponds to the shift comparison itself. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open MonoidalCategory Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.HigherRight
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve CoherentNerve.Right ConeTrack Moore
variable {k : Type u} [Field k] {A X Y : Ch k}


namespace Sample
open FieldStages.Weights.Telescope.Compact (push push_id push_apply push_zero encode_zero)
open FieldStages.Weights.Telescope.Compact.Example (source line_good)
open FieldStages.Weights.Telescope.Idem (index action)
local notation "Q" => HomotopyCategory.quotient (ModuleCat ℚ) (ComplexShape.up ℤ)
local notation "K" => HomotopyCategory (ModuleCat ℚ) (ComplexShape.up ℤ)
abbrev L := source⟦((2 : ℕ) : ℤ)⟧
abbrev e := ((Q).commShiftIso ((2 : ℕ) : ℤ)).app source

private theorem id_ne : (𝟙 ((Q).obj source)) ≠ 0 := by
  intro h
  let u := normalizedShiftedHomEquiv ℚ source
    FieldStages.Weights.Telescope.Compact.Example.L 1
  apply normalizedFieldMappingClass_ne_zero ℚ
  apply u.injective
  rw [map_zero,← id_comp (u _),h,zero_comp]

abbrev generator : mappingHomology ℚ 2 source L :=
  (FieldStages.Weights.Telescope.Compact.encode 2 source L).symm e.inv

theorem generator_ne : generator ≠ 0 := by
  intro g
  have a := congrArg (FieldStages.Weights.Telescope.Compact.encode 2 source L) g
  rw [generator,Equiv.apply_symm_apply,encode_zero] at a
  have b := e.inv_hom_id
  rw [a,zero_comp] at b
  apply id_ne
  apply (shiftFunctor K ((2 : ℕ) : ℤ)).map_injective
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_zero]
  exact b.symm

def sample (r : ℚ) : S source L 1 :=
  (onto (A:=source) (X:=L) (n:=1) (r • generator)).choose

theorem sample_class (r : ℚ) : cls (sample r) = r • generator :=
  (onto (A:=source) (X:=L) (n:=1) (r • generator)).choose_spec

abbrev T := L ⊞ L
abbrev left : L ⟶ T := biprod.inl
abbrev right : L ⟶ T := biprod.inr
abbrev proj : T ⟶ L := biprod.fst
abbrev p := proj ≫ left
theorem idem : p ≫ p = p := by simp [p,proj,left]
abbrev D : ℕ ⥤ Ch ℚ := index ⋙ action p idem
abbrev u : 0 ⟶ (1 : ℕ) := homOfLE (by decide)
theorem next : D.map u = p := rfl


abbrev plus := send left (sample 1)
abbrev minus := send left (sample (-1))
abbrev lost := send right (sample 1)

theorem before : ¬ Based lost (unit source T 1) := by
  intro e
  have a := (based_iff _ _).mp e
  rw [unit_cls,send_cls] at a
  have b := congrArg (push 2 source (biprod.snd : T ⟶ L)).hom a
  rw [map_zero,push_apply,right,biprod.inr_snd,push_id] at b
  change cls (sample 1) = 0 at b
  rw [sample_class,one_smul] at b
  exact generator_ne b

theorem after : Based (send (D.map u) lost) (unit source _ 1) := by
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
  have z := congrArg (push 2 source b).hom ((based_iff _ _).mp w)
  simp only [send_cls,push_apply,assoc,h,push_id,ModuleCat.hom_id,LinearMap.id_apply] at z
  change cls (sample r) = cls (sample s) at z
  rw [sample_class,sample_class] at z
  exact smul_left_injective ℚ generator_ne z

theorem retained {r s : ℚ}
    (e : Based (send (leg D 0) (send left (sample r))) (send (leg D 0) (send left (sample s)))) :
    r = s := by
  obtain ⟨j,a,w⟩ := (same D 1 (line_good 0) (i:=0) (send left (sample r))
    (send left (sample s))).mp e
  exact recover left (D.map a) proj r s
    ((assoc _ _ _).symm.trans ((congrArg (· ≫ proj) (stable a)).trans biprod.inl_fst)) w


theorem signed :
    ¬ Based (send (leg D 0) plus) (send (leg D 0) minus) ∧
    name (send (leg D 0) plus) + name (send (leg D 0) minus) = 0 ∧
    Based (send (leg D 0) lost) (unit source _ 1) := by
  refine ⟨fun v => (by norm_num : (1 : ℚ) ≠ -1) (retained v),?_,?_⟩
  · apply (groupIso source _ 1).injective
    rw [map_add,map_zero]
    change cls (send (leg D 0) plus) + cls (send (leg D 0) minus) = 0
    simp only [plus,minus,send_cls,sample_class,one_smul,neg_one_smul,map_neg,add_neg_cancel]
  exact (null_iff D 1 (line_good 0) (i:=0) lost).mpr ⟨1,u,after⟩

end Sample
end GLCFoundations.FilteredField.HigherRight
