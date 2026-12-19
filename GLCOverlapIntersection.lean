import GLCOverlapCombine
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Overlap
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (reverse clock)
open CoherentNerve.Right ( tip extend arr)
open Lifting (BeforeLast Horn Kept)
open Cylinder (route route_start route_end)
local notation "𝕀" => EndpointPath.I
variable {X Y S K L P : SSet.{u+1}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}
open SpaceBridge (Out)
variable {d : K ⟶ S} {b y : ConeData d 0} {A : P.Subcomplex} {m : (A : SSet) ⟶ Out b y}
  {α : P ⟶ Right.space b.tip y.tip}
namespace Chart
variable (u : Chart m α) (W : K.Subcomplex)

abbrev overlap (U W : K.Subcomplex) := (U ⊓ W : K.Subcomplex).toSSet
abbrev left (U W : K.Subcomplex) : overlap U W ⟶ (U : SSet) :=
  Subpresheaf.homOfLe inf_le_left
abbrev right (U W : K.Subcomplex) : overlap U W ⟶ (W : SSet) :=
  Subpresheaf.homOfLe inf_le_right

abbrev drop (d : K ⟶ S) (U W : K.Subcomplex) :=
  restrict (right U W) (d := W.ι ≫ d) rfl

abbrev old : P ⟶ Out ((drop d u.dom W).app _ (seen W b))
    ((drop d u.dom W).app _ (seen W y)) :=
  u.val ≫ Maps.act (restrict (left u.dom W) rfl) _ _

theorem drop_lifts [SSet.Quasicategory S] (d : K ⟶ S) (U W : K.Subcomplex) :
    BeforeLast (drop d U W) := by
  haveI : Mono (right U W) := by
    rw [NatTrans.mono_iff_mono_app]
    intro t
    exact (mono_iff_injective _).mpr (fun _ _ h => Subtype.ext (congrArg (fun z : W.obj t => z.val) h))
  intro n i hn
  exact Assembly.restrict_lifts (d := W.ι ≫ d) (right U W) rfl hn

/-- A fixed-source extension on W agreeing on the intersection
automatically has the old apex, even when the intersection is empty. -/
theorem neighbor :
    Solved (drop d u.dom W) A (m ≫ cut W b y) (u.old W) ↔
      ∃ v : Chart m α, v.dom = W ∧ u.Agree v := by
  constructor
  · rintro ⟨F,l,r⟩
    have eq (t) (x : P.obj t) := congrArg Subtype.val (congrFun (NatTrans.congr_app r t) x)
    refine ⟨⟨W,F,fun t x => (congrArg ConeData.tip (eq t x)).trans (u.tipEq t x),l⟩,rfl,?_⟩
    intro t x s z h k
    exact (congrFun (NatTrans.congr_app (congrArg ConeData.cells (eq t x)) s)
      ⟨z,h,k⟩).symm
  rintro ⟨v,rfl,h⟩
  refine ⟨v.val,v.rel,?_⟩
  apply NatTrans.ext
  funext t x
  apply Subtype.ext
  apply ConeData.ext
  · exact (v.tipEq t x).trans (u.tipEq t x).symm
  apply NatTrans.ext
  funext s z
  exact (h t x s z.val z.property.1 z.property.2).symm

theorem neighbor_iff [SSet.Quasicategory S] {q : ConeData (W.ι ≫ d) 0}
    {e : ConeData (W.ι ≫ d) 1} (s : (under _).δ 1 e = q)
    (l : (under _).δ 0 e = seen W b) :
    (∃ v : Chart m α, v.dom = W ∧ u.Agree v) ↔
      ∃ N : P ⟶ Out q (seen W y),
        Match (drop d u.dom W) e A (m ≫ cut W b y) (u.old W) N := by
  letI := Assembly.under_quasi (W.ι ≫ d)
  exact (u.neighbor W).symm.trans (match_iff (drop_lifts d _ _) s l)

end Chart

end GLCFoundations.FilteredField.Overlap
