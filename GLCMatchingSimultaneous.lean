import GLCMatchingFamily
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
variable {ι : Type u} {W : K.Subcomplex} {U : ι → K.Subcomplex}

abbrev shrink (b y : ConeData d 0) {V W : K.Subcomplex} (h : V ≤ W) :
    Out (seen W b) (seen W y) ⟶ Out (seen V b) (seen V y) :=
  Maps.act (restrict (Subpresheaf.homOfLe h) rfl) (seen W b) (seen W y)

/-- Extend a nonempty system of joint prescriptions into the *whole*
window. Its mixed cells outside the union are part of the conclusion.
All equalities below are equalities of maps of simplicial sets. -/
theorem simultaneous [SSet.Quasicategory S] [Nonempty ι] {c : EndCap (𝟙 (W : SSet))}
    (h : ∀ i, Stable c (U i)) (r : Data a U) :
    ∃ H : P ⟶ Out (seen W b) (seen W y), A.ι ≫ H = a ≫ cut W b y ∧
      ∀ i, H ≫ shrink b y (h i).sub = r.val i := by
  let j := Classical.arbitrary ι
  obtain ⟨u,l,_,p⟩ := r.gather h j
  obtain ⟨H,rH,e⟩ := (u.neighbor W).mpr (grow u W p)
  refine ⟨H,rH,?_⟩
  intro i
  apply NatTrans.ext
  funext t x
  have k := congrArg Subtype.val (congrFun (NatTrans.congr_app e t) x)
  apply Subtype.ext
  apply ConeData.ext
  · exact (congrArg ConeData.tip k).trans ((u.tipEq t x).trans
      ((r.chart (fun i => (h i).tip) j i).tipEq t x).symm)
  apply NatTrans.ext
  funext s z
  have hz := (l i).1 s z.property
  exact (congrFun (NatTrans.congr_app (congrArg ConeData.cells k) s)
    ⟨z.val,hz,(h i).sub s z.property⟩).trans
      ((l i).2 t x s z.val z.property hz).symm

/-- The exact cylinder in the earlier overlap criterion now exists,
including one prescribed chart on the union of all the pieces. -/
theorem matched [SSet.Quasicategory S] {c : EndCap (𝟙 (W : SSet))}
    (h : ∀ i, Stable c (U i)) (r : Data a U) (j : ι)
    {q : ConeData (W.ι ≫ d) 0} {e : ConeData (W.ι ≫ d) 1}
    (s : (under _).δ 1 e = q) (l : (under _).δ 0 e = seen W b) :
    ∃ u : Chart a (r.apexAt j), (∀ i, r.chart (fun k => (h k).tip) j i ≤ u) ∧
      u.dom ≤ W ∧ Overlap.Fits u W q e := by
  obtain ⟨u,v,w,p⟩ := r.gather h j
  exact ⟨u,v,w,cylinder u W p s l⟩

end GLCFoundations.FilteredField.Matching
