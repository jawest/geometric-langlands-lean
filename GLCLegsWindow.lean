import GLCLegsCriterion
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Legs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (clock)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Matching (shrink)
open Assembly (Covers)
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open EndpointPath (I hold)
variable {X Y Z S K P : SSet.{u+1}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {d : K ⟶ S} {b y : ConeData d 0} {A : P.Subcomplex}
  {a : (A : SSet) ⟶ Out b y} {α : P ⟶ Right.space b.tip y.tip}
variable [SSet.Quasicategory S] {W V : K.Subcomplex} {c : EndCap (𝟙 (W : SSet))}

theorem tip_covers (h : Matching.Stable c V) (b y : ConeData d 0) :
    Covers (shrink b y h.sub) := by
  let f := Subpresheaf.homOfLe h.sub
  haveI : Mono f := by
    rw [NatTrans.mono_iff_mono_app]
    intro t
    exact (mono_iff_injective _).mpr (fun _ _ e => Subtype.ext (congrArg (fun z : W.obj t => z.val) e))
  have l : Matching.Preserved c f := by
    refine ⟨⟨⟨_,h.tip⟩,rfl⟩,?_⟩
    intro n x
    exact ⟨⟨_,h.add (f.app _ x) x.property⟩,rfl⟩
  exact (Matching.restriction (c := W.ι ≫ d) l rfl).right (seen W b) (seen W y)

abbrev project (u : Chart a α) (W : K.Subcomplex) :=
  Maps.act (Chart.drop d u.dom W) (seen W b) (seen W y)

theorem old_left (u : Chart a α) (W : K.Subcomplex) : Cylinder.Left (project u W) := by
  intro n i f g e
  have sq : CommSq f (Λ[n+1,i.castSucc]).ι (project u W) g := ⟨e⟩
  haveI := Lifting.BeforeLast.right (Chart.drop_lifts d u.dom W) (seen W b) (seen W y) i.castSucc
  exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩

/-- The old domain can omit every new cone leg. Choose a solution on
the tip piece. Compare its reference only over the old intersection,
by a homotopy constant on A. -/
def Pass (u : Chart a α) (h : Matching.Stable c V) : Prop :=
  ∃ v : AtTip A (a ≫ cut W b y) (shrink b y h.sub),
    OnBoundary A ((a ≫ cut W b y) ≫ project u W)
      (reference (tip_covers h b y) v ≫ project u W) (u.old W)

theorem neighbor_iff (u : Chart a α) (h : Matching.Stable c V) :
    (∃ v : Chart a α, v.dom = W ∧ u.Agree v) ↔ Pass u h :=
  (u.neighbor W).symm.trans (criterion (old_left u W) (tip_covers h b y) _ _)

theorem fits_iff (u : Chart a α) (h : Matching.Stable c V)
    {q : ConeData (W.ι ≫ d) 0} {e : ConeData (W.ι ≫ d) 1}
    (i : (under _).δ 1 e = q) (j : (under _).δ 0 e = seen W b) :
    Overlap.Fits u W q e ↔ Pass u h :=
  (u.neighbor_iff W i j).symm.trans (neighbor_iff u h)

theorem enlarge (u : Chart a α) (h : Matching.Stable c V) (p : Pass u h) :
    ∃ z : Chart a α, u ≤ z ∧ z.dom = u.dom ⊔ W := by
  obtain ⟨v,e,k⟩ := (neighbor_iff u h).mpr p
  obtain ⟨z,i,_,j⟩ := Chart.merge (Matching.rim u) k
  exact ⟨z,i,j.trans (congrArg (u.dom ⊔ ·) e)⟩

end GLCFoundations.FilteredField.Legs
