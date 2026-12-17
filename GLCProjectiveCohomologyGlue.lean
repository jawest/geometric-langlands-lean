import GLCProjectiveCohomologyPairs

/-! A maximal-lift argument on Noetherian spaces. Two-open differences suffice on every open, including non-affine unions. -/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace GLC1.ProjectiveLine.Cohomology
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

variable {X : TopCat.{u}} {S : ShortComplex (Ab X)} {W : Opens X}

def Lifts (S : ShortComplex (Ab X)) (s : Sec S.X₃ W) (U : Opens X) :=
  ∃ e : U ≤ W, ∃ a : Sec S.X₂ U, app S.g U a = res S.X₃ e s

private theorem reverse {F : Ab X} {U V : Opens X} {a : Sec F U} {b : Sec F V}
    (e : res F inf_le_left a = res F (show U ⊓ V ≤ V from inf_le_right) b) :
    res F inf_le_left b = res F (show V ⊓ U ≤ U from inf_le_right) a := by
  have h := congrArg (res F (inf_comm V U).le) e.symm
  rwa [res_res, res_res] at h

theorem union_lift (h : S.ShortExact) (H : PairwiseLifts S.X₁) (s : Sec S.X₃ W)
    {U V : Opens X} (u : Lifts S s U) (v : Lifts S s V) : Lifts S s (U ⊔ V) := by
  obtain ⟨i, a, ha⟩ := u
  obtain ⟨j, b, hb⟩ := v
  obtain ⟨x, y, hx, hy, hxy⟩ := adjust h H i j s a ha b hb
  let D : Bool → Opens X := fun t => if t then V else U
  let inc : ∀ t, D t ⟶ U ⊔ V := fun t => homOfLE (by cases t; exact le_sup_left; exact le_sup_right)
  have cov : U ⊔ V ≤ iSup D := sup_le (le_iSup D false) (le_iSup D true)
  let a' : ∀ t, Sec S.X₂ (D t) := fun t => by cases t; exact x; exact y
  have hc : TopCat.Presheaf.IsCompatible S.X₂.val D a' := by
    intro l m
    cases l <;> cases m
    · rfl
    · exact hxy
    · exact reverse (F := S.X₂) (U := U) (V := V) (a := x) (b := y) hxy
    · rfl
  obtain ⟨z, hz, _⟩ := TopCat.Sheaf.existsUnique_gluing' S.X₂ D _ inc cov a' hc
  refine ⟨sup_le i j, z, TopCat.Sheaf.eq_of_locally_eq' S.X₃ D _ inc cov _ _ ?_⟩
  intro t
  change res S.X₃ (inc t).le (app S.g _ z) = res S.X₃ (inc t).le (res S.X₃ _ s)
  rw [natural, res_res, show res S.X₂ (inc t).le z = a' t from hz t]
  cases t
  · exact hx
  · exact hy

theorem sections_surjective [NoetherianSpace X] (h : S.ShortExact)
    (H : PairwiseLifts S.X₁) (W : Opens X) : Function.Surjective (app S.g W) := by
  intro s
  haveI := h.epi_g
  have nonempty : Set.Nonempty {U | Lifts S s U} := by
    refine ⟨⊥, bot_le, 0, ?_⟩
    refine TopCat.Sheaf.eq_of_locally_eq' S.X₃ (fun _ : Empty => ⊥) ⊥
      (fun _ => 𝟙 _) bot_le _ _ (fun i => i.elim)
  obtain ⟨U, hu, hmax⟩ := wellFounded_gt.has_min _ nonempty
  obtain ⟨i, a, ha⟩ := show Lifts S s U from hu
  have eq : U = W := by
    refine le_antisymm i ?_
    intro x hx
    obtain ⟨V, hv, e, b, hb⟩ := local_lifts S.g W s x hx
    have hle : U ⊔ V ≤ U := (eq_of_le_of_not_lt le_sup_left
      (hmax _ (union_lift h H s hu ⟨e, b, hb⟩))).ge
    exact hle (Or.inr hv)
  subst W
  refine ⟨a, ha.trans ?_⟩
  change S.X₃.val.map (𝟙 (op U)) s = s
  rw [S.X₃.val.map_id]
  rfl

end
end GLC1.ProjectiveLine.Cohomology
