import GLCMatchingRestriction
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Matching
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (reverse clock)
open CoherentNerve.Right (arr extend)
open FiniteSubcomplex.Envelope
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Windows (Bounds part)
local notation "𝕀" => EndpointPath.I
variable {X Y S K L P : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {d : K ⟶ S} {b y : ConeData d 0} {A : P.Subcomplex}
  {a : (A : SSet) ⟶ Out b y} {α : P ⟶ Right.space b.tip y.tip}
open Overlap.Chart (drop right)

theorem rim (u : Chart a α) :
    A.ι ≫ α = a ≫ Maps.act (target d) b y := by
  apply NatTrans.ext
  funext t x
  apply Subtype.ext
  exact (u.tipEq t x.val).symm.trans
    (congrArg (fun z : (Out (seen u.dom b) (seen u.dom y)).obj t => z.val.tip)
      (congrFun (NatTrans.congr_app u.rel t) x))

/-- Enlarge the chart, fixing both the parameter boundary and the old
chart on the entire intersection. The old chart supplies the apex family. -/
theorem grow [SSet.Quasicategory S] (u : Chart a α) (W : K.Subcomplex)
    {c : EndCap (𝟙 (W : SSet))} (h : Preserved c (right u.dom W)) :
    ∃ v : Chart a α, v.dom = W ∧ u.Agree v := by
  haveI : Mono (right u.dom W) := by
    rw [NatTrans.mono_iff_mono_app]
    intro t
    exact (mono_iff_injective _).mpr (fun _ _ e => Subtype.ext (congrArg (fun z : W.obj t => z.val) e))
  have cov : Assembly.Covers (drop d u.dom W) := restriction h rfl
  haveI := right_lifting (cov.right (seen W b) (seen W y)) A.ι
  have sq : CommSq (a ≫ cut W b y) A.ι (Maps.act (drop d u.dom W) (seen W b) (seen W y))
      (u.old W) := by
    constructor
    unfold Chart.old
    rw [← assoc A.ι,u.rel]
    rfl
  exact (u.neighbor W).mp ⟨sq.lift,sq.fac_left,sq.fac_right⟩

theorem cylinder [SSet.Quasicategory S] (u : Chart a α) (W : K.Subcomplex)
    {c : EndCap (𝟙 (W : SSet))} (h : Preserved c (right u.dom W))
    {q : ConeData (W.ι ≫ d) 0} {e : ConeData (W.ι ≫ d) 1}
    (i : (under _).δ 1 e = q) (j : (under _).δ 0 e = seen W b) :
    Overlap.Fits u W q e := (u.neighbor_iff W i j).mp (grow u W h)

theorem enlarge [SSet.Quasicategory S] (u : Chart a α) (W : K.Subcomplex)
    {c : EndCap (𝟙 (W : SSet))} (h : Preserved c (right u.dom W)) :
    ∃ z : Chart a α, u ≤ z ∧ z.dom = u.dom ⊔ W := by
  obtain ⟨v,e,k⟩ := grow u W h
  obtain ⟨z,i,_,j⟩ := Chart.merge (rim u) k
  exact ⟨z,i,j.trans (congrArg (u.dom ⊔ ·) e)⟩

end GLCFoundations.FilteredField.Matching
