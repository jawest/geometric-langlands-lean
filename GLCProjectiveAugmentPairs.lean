import GLCProjectiveAugmentSections
import GLCProjectiveCohomologyVanishing

/-! Local versions of the proved two-open acyclicity criterion. Transfer by chartwise bijections, open cuts and binary biproducts. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Augmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open TopologicalSpace Cohomology
variable {X : TopCat.{u}} {F G : Ab X} {U V W : Opens X}

def Below (F : Ab X) (W : Opens X) : Prop :=
  ∀ U V : Opens X, U ≤ W → V ≤ W → ∀ x : Sec F (U ⊓ V),
    ∃ a : Sec F U, ∃ b : Sec F V, res F inf_le_left a - res F inf_le_right b = x

theorem below_of_map (f : F ⟶ G) (bij : ∀ U, U ≤ W → Function.Bijective (app f U))
    (h : Below G W) : Below F W := by
  intro U V u v x
  obtain ⟨a,b,e⟩ := h U V u v (app f _ x)
  obtain ⟨c,rfl⟩ := (bij U u).surjective a
  obtain ⟨d,rfl⟩ := (bij V v).surjective b
  refine ⟨c,d,(bij _ (inf_le_left.trans u)).injective ?_⟩
  rw [map_sub, ← natural, ← natural, e]

theorem below_cut (h : Below F W) : PairwiseLifts (cut W F) := by
  intro U V x
  have e : (U ⊓ W) ⊓ (V ⊓ W) ≤ U ⊓ V ⊓ W :=
    le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right)
  have g : U ⊓ V ⊓ W ≤ (U ⊓ W) ⊓ (V ⊓ W) :=
    le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
      (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
  obtain ⟨a,b,ha⟩ := h _ _ inf_le_right inf_le_right (res F e x)
  refine ⟨a,b,(res_injective F e g) ?_⟩
  change res F e (res F (inf_le_inf_right W inf_le_left) a -
    res F (inf_le_inf_right W inf_le_right) b) = _
  rw [map_sub, res_res, res_res]
  exact ha

theorem pairs_sum (h : PairwiseLifts F) (g : PairwiseLifts G) : PairwiseLifts (F ⊞ G) := by
  intro U V x
  obtain ⟨a,b,e⟩ := h U V (pair F G _ x).1
  obtain ⟨c,d,j⟩ := g U V (pair F G _ x).2
  refine ⟨(pair F G U).symm (a,c), (pair F G V).symm (b,d), (pair F G _).injective ?_⟩
  have p {A B : Opens X} (i : A ≤ B) (y : Sec (F ⊞ G) B) :
      pair F G A (res _ i y) =
      (res F i (pair F G B y).1, res G i (pair F G B y).2) :=
    Prod.ext (natural biprod.fst i y).symm (natural biprod.snd i y).symm
  rw [map_sub, p, p, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact Prod.ext e j

theorem pairs_zero (h : IsZero F) : PairwiseLifts F := by
  intro U V x
  refine ⟨0,0,?_⟩
  rw [map_zero, map_zero, sub_zero]
  exact congrArg (fun l : F ⟶ F => app l _ x) (h.eq_of_src 0 (𝟙 F))

end
end GLC1.ProjectiveLine.Cartier.Augmentation
