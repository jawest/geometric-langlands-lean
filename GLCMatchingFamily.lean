import GLCMatchingGrow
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

/-- The prescribed maps concern the original right spaces. Agreement
is required on mixed cells in all degrees. There is no apex input. -/
structure Data (a : (A : SSet) ⟶ Out b y) (U : ι → K.Subcomplex) where
  val : ∀ i, P ⟶ Out (seen (U i) b) (seen (U i) y)
  rel : ∀ i, A.ι ≫ val i = a ≫ cut (U i) b y
  agree : ∀ i j t (x : P.obj t) s (z : K.obj s) (h : z ∈ (U i).obj s) (k : z ∈ (U j).obj s),
    ((val i).app t x).val.cells.app s ⟨z,h⟩ = ((val j).app t x).val.cells.app s ⟨z,k⟩

structure Stable (c : EndCap (𝟙 (W : SSet))) (V : K.Subcomplex) : Prop where
  sub : V ≤ W
  tip : c.top.val ∈ V.obj _
  add : ∀ {n : ℕ} (x : (W : SSet) _⦋n⦌), x.val ∈ V.obj _ → (c.add x).val ∈ V.obj _

namespace Data
variable (r : Data a U)

def apexAt (i : ι) : P ⟶ Right.space b.tip y.tip :=
  r.val i ≫ Maps.act (target _) (seen (U i) b) (seen (U i) y)

/-- Read the common apex off one indexing vertex, at every parameter. -/
theorem same {z : K _⦋0⦌} (h : ∀ i, z ∈ (U i).obj _) (i j : ι) :
    r.apexAt i = r.apexAt j := by
  apply NatTrans.ext
  funext t x
  apply Subtype.ext
  have e (k : ι) := congrFun (NatTrans.congr_app ((r.val k).app t x).val.tail (op ⦋0⦌)) ⟨z,h k⟩
  exact (e i).symm.trans ((congrArg ((Cocones.apex S _).app (op ⦋0⦌))
    (r.agree i j t x _ z (h i) (h j))).trans (e j))

def chart {z : K _⦋0⦌} (h : ∀ i, z ∈ (U i).obj _) (j i : ι) : Chart a (r.apexAt j) where
  dom := U i
  val := r.val i
  tipEq t x := congrArg Subtype.val (congrFun (NatTrans.congr_app (r.same h i j) t) x)
  rel := r.rel i

theorem gather {c : EndCap (𝟙 (W : SSet))} (h : ∀ i, Stable c (U i)) (j : ι) :
    ∃ u : Chart a (r.apexAt j), (∀ i, r.chart (fun k => (h k).tip) j i ≤ u) ∧
      u.dom ≤ W ∧ Preserved c (Chart.right u.dom W) := by
  let f := r.chart (fun k => (h k).tip) j
  obtain ⟨u,v,e⟩ := Chart.upper (rim (f j)) (Set.range f) (by
    rintro _ ⟨i,rfl⟩ _ ⟨k,rfl⟩
    exact r.agree i k)
  have le (i) := v (f i) ⟨i,rfl⟩
  refine ⟨u,le,?_,⟨⟨⟨c.top.val,(le j).1 _ (h j).tip,c.top.property⟩,rfl⟩,?_⟩⟩
  · intro t x hx
    obtain ⟨_,⟨i,rfl⟩,m⟩ := (e t x).mp hx
    exact (h i).sub _ m
  intro n x
  obtain ⟨_,⟨i,rfl⟩,m⟩ := (e _ x.val).mp x.property.1
  let w := c.add ((Chart.right u.dom W).app _ x)
  exact ⟨⟨w.val,(le i).1 _ ((h i).add _ m),w.property⟩,rfl⟩

end Data

end GLCFoundations.FilteredField.Matching
