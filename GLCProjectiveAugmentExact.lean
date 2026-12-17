import GLCProjectiveAugmentSections
import GLCProjectiveAugmentRow

/-! Exactness of the augmented two-open row by unique gluing and local lifts. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Augmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open TopologicalSpace Cohomology
variable {X : TopCat.{u}} {F G : Ab X} {U V W : Opens X}

variable (F : Ab X)
theorem branches (x : Sec F W) : pair (cut U F) (cut V F) W (app (row U V F).f W x) =
    (res F inf_le_left x, res F inf_le_left x) := by
  apply Prod.ext
  · exact congrArg (fun l : F ⟶ cut U F => app l W x)
      (biprod.lift_fst (restrict F U) (restrict F V))
  · exact congrArg (fun l : F ⟶ cut V F => app l W x)
      (biprod.lift_snd (restrict F U) (restrict F V))

theorem difference (a : Sec (cut U F ⊞ cut V F) W) :
    app (row U V F).g W a =
    res F (inf_le_inf_left W (show U ⊓ V ≤ U from inf_le_left)) (pair _ _ W a).1 -
    res F (inf_le_inf_left W inf_le_right) (pair _ _ W a).2 := rfl

theorem branch_onto (e : W ≤ U ∨ W ≤ V) : Function.Surjective (app (row U V F).g W) := by
  intro x
  rcases e with h|h
  · obtain ⟨b, hb⟩ := (sameOpen F (inf_le_inf_left W (show U ⊓ V ≤ V from inf_le_right))
      (le_inf inf_le_left (le_inf (inf_le_left.trans h) inf_le_right))).surjective (-x)
    refine ⟨(pair _ _ W).symm (0,b), ?_⟩
    rw [difference, AddEquiv.apply_symm_apply, hb, map_zero, zero_sub, neg_neg]
  · obtain ⟨a, ha⟩ := (sameOpen F (inf_le_inf_left W (show U ⊓ V ≤ U from inf_le_left))
      (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans h)))).surjective x
    refine ⟨(pair _ _ W).symm (a,0), ?_⟩
    rw [difference, AddEquiv.apply_symm_apply, ha, map_zero, sub_zero]

variable (cov : U ⊔ V = ⊤)
include cov
theorem unique (a : Sec F (W ⊓ U)) (b : Sec F (W ⊓ V))
    (e : res F (inf_le_inf_left W (show U ⊓ V ≤ U from inf_le_left)) a =
      res F (inf_le_inf_left W inf_le_right) b) :
    ∃! t : Sec F W, res F inf_le_left t = a ∧ res F inf_le_left t = b := by
  let D := fun i : Bool => if i then W ⊓ V else W ⊓ U
  let inc : ∀ i, D i ⟶ W := fun i => homOfLE (by cases i <;> exact inf_le_left)
  have h : W ≤ iSup D := calc
    _ = (W ⊓ U) ⊔ (W ⊓ V) := by rw [← inf_sup_left, cov, inf_top_eq]
    _ ≤ _ := sup_le (le_iSup D false) (le_iSup D true)
  let s : ∀ i, Sec F (D i) := fun i => by cases i; exact a; exact b
  have hc : TopCat.Presheaf.IsCompatible F.val D s := by
    intro i j
    cases i <;> cases j
    · rfl
    · have eq := congrArg (res F (show D false ⊓ D true ≤ W ⊓ (U ⊓ V) from
        le_inf (inf_le_left.trans inf_le_left)
          (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))) e
      rw [res_res, res_res] at eq
      exact eq
    · have eq := congrArg (res F (show D true ⊓ D false ≤ W ⊓ (U ⊓ V) from
        le_inf (inf_le_left.trans inf_le_left)
          (le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right)))) e.symm
      rw [res_res, res_res] at eq
      exact eq
    · rfl
  obtain ⟨t, ht, hu⟩ := TopCat.Sheaf.existsUnique_gluing' F D W inc h s hc
  refine ⟨t, ⟨ht false, ht true⟩, ?_⟩
  rintro t' ⟨ha,hb⟩
  apply hu
  rintro (_|_)
  · exact ha
  · exact hb

theorem row_exact : (row U V F).ShortExact := by
  refine ShortComplex.ShortExact.mk' (exact_on_sections _ ?_) ?_ (local_epi _ ?_)
  · intro W a ha
    rw [difference, sub_eq_zero] at ha
    obtain ⟨t, ht, _⟩ := unique F cov _ _ ha
    refine ⟨t, (pair _ _ W).injective ?_⟩
    rw [branches]
    exact Prod.ext ht.1 ht.2
  · constructor
    intro B f g e
    ext W x
    have h := congrArg (fun l : B ⟶ (row U V F).X₂ =>
      pair (cut U F) (cut V F) W.unop (app l W.unop x)) e
    change pair _ _ W.unop (app (row U V F).f _ (app f _ x)) =
      pair _ _ W.unop (app (row U V F).f _ (app g _ x)) at h
    rw [branches, branches] at h
    exact (unique F cov _ _ (show res F (inf_le_inf_left W.unop inf_le_left)
      (res F inf_le_left (app g _ x)) = res F (inf_le_inf_left W.unop inf_le_right)
        (res F inf_le_left (app g _ x)) by rw [res_res, res_res])).unique
      ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩ ⟨rfl, rfl⟩
  · intro W x hx
    have h : x ∈ U ⊔ V := by rw [cov]; trivial
    rcases h with h|h
    · exact ⟨W ⊓ U, ⟨hx,h⟩, inf_le_left, branch_onto F (.inl inf_le_right)⟩
    · exact ⟨W ⊓ V, ⟨hx,h⟩, inf_le_left, branch_onto F (.inr inf_le_right)⟩

end
end GLC1.ProjectiveLine.Cartier.Augmentation
