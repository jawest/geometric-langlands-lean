import GLCProjectiveCartierTotalCoordinates

/-! Chart differentiation on the inverse images and comparison on the Laurent intersection by surjectivity. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
namespace GLC1.ProjectiveLine.Cartier.Pushed
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 200000
open TwoChart
variable (k : Type u) [Field k]
local notation "Z" => model k

open Direct GLCAffineCartier.Regular
open scoped Cech
variable (p : ℕ) [NeZero p] [CharP k p]
local notation "O" => downstairs k 1
local notation "Ω" => downstairs k X
local notation "P" => Global.term k p 1
local notation "D" => Global.pushD k p
local notation "τ" i => SectionOp.direct (Global.onChart k p i) (chartMap k i)

private theorem fixed_D {V U : (Z).Opens} (h : V = U) (x : S k (O).glued V) :
    identify k (Ω).glued h (Global.derivative k p V x) =
      Global.derivative k p U (identify k (O).glued h x) := by
  subst V
  rfl

theorem fixed_chart_D (x : C₀ k P) (i : Side.{u}) :
    atChart k (Ω).glued (fixedFaces k p (Ω).glued (faces D x)) i =
      Global.derivative k p (chart k i)
        (atChart k (O).glued (fixedFaces k p (O).glued x) i) := by
  have aux (s : Side.{u}) (y : S k P (chart k s)) :
      onFixed k p (Ω).glued _ (PowerCover.chart_preimage k p s) (act D (chart k s) y) =
      Global.derivative k p (chart k s)
        (onFixed k p (O).glued _ (PowerCover.chart_preimage k p s) y) :=
    (congrArg (identify k (Ω).glued (PowerCover.chart_preimage k p s))
      (Global.pushD_app k p (chart k s) y)).trans (fixed_D k p (PowerCover.chart_preimage k p s) y)
  cases i
  · exact aux Side.zero x.1
  · exact aux Side.infinity x.2

private theorem on_top (i : Side.{u}) (x : Cech.Chart k i) :
    (τ i).app ⊤ x = DeRham.localD k i x := by
  let f := Sections.coordinate k i x
  have h : Equalizer.polynomial k i f = x :=
    (Sections.coordinate k i).injective (Sections.coordinate_polynomial k i f)
  refine (congrArg ((τ i).app ⊤) h.symm).trans ?_
  refine (action_numerator (ModuleCat.of k[X] k[X]) (chartOperator k p i) ⊤ f).trans ?_
  exact (Sections.coordinate k i).injective
    ((Sections.coordinate_polynomial k i (affineD k i f)).trans (DeRham.localD_apply k i x).symm)

private theorem on_chart (i : Side.{u}) (x : Cech.Chart k i) :
    (τ i).app (chart k i) (chartRes k i x) = chartRes k i (DeRham.localD k i x) :=
  ((τ i).res (homOfLE (show chart k i ≤ ⊤ from le_top)) x).trans
    (congrArg (chartRes k i) (on_top k p i x))

theorem chart_comparison (x : C₀ k P) :
    readPair k p (FormSum.signedLine k) (faces D x) =
      DeRham.chartD k (readPair k p (functionLine k) x) := by
  have h (i : Side.{u}) :
      coord k (readPair k p (FormSum.signedLine k) (faces D x)) i =
        DeRham.localD k i (coord k (readPair k p (functionLine k) x) i) := by
    apply (chartRes k i).injective
    rw [read_proj _ _ _ (form_proj k), ← on_chart k p, read_proj _ _ _ (function_proj k),
      fixed_chart_D]
    exact Global.derivative_chart k p _ _ _
  exact Prod.ext (h Side.zero) (h Side.infinity)

theorem edge_comparison (x : C₁ k P) :
    readEdge k p (FormSum.signedLine k) (edge D x) =
      DeRham.overlapD k (readEdge k p (functionLine k) x) := by
  obtain ⟨y, hy⟩ := DeRham.functions_surjective k (readEdge k p (functionLine k) x)
  obtain ⟨z, rfl⟩ := (readPair k p (functionLine k)).surjective y
  have h : δ P z = x := (readEdge k p (functionLine k)).injective
    ((read_square k p _ z).trans hy)
  rw [← h, ← square, read_square, chart_comparison, DeRham.square, read_square]

end
end GLC1.ProjectiveLine.Cartier.Pushed
