import GLCProjectiveZeroCoordinates
import GLCProjectiveZeroGlued

/-! Read the differential on the two chart opens. Surjectivity of the difference for functions determines the overlap derivative. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.RegularDR
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open AlgebraicGeometry ModuleCat GLCSchemeModulePullback GLCAffineCartier.Regular
open Cartier TwoChart Cartier.Direct Polynomial
variable (k : Type u) [Field k]
local notation "L₀" => LaurentPolynomial k
local notation "A" => Spec (CommRingCat.of k[X])
local notation "Z" => model k
local notation "ι" i => chartMap k i
local notation "j" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing k i)))
local notation "l₀" => (j Side.zero) ≫ ι Side.zero
local notation "O₀" => downstairs k 1
local notation "Ω₁" => downstairs k X
open scoped Cech
open Cartier.Pushed
local notation "τ" i => SectionOp.direct (onChart k i) (chartMap k i)

def differentiatePair (x : C₀ k (O₀).glued) : C₀ k (Ω₁).glued :=
  (derivative k (chart k Side.zero) x.1, derivative k (chart k Side.infinity) x.2)

theorem derivative_at (x : C₀ k (O₀).glued) (i : Side.{u}) :
    atChart k (Ω₁).glued (differentiatePair k x) i =
      derivative k (chart k i) (atChart k (O₀).glued x i) := by
  cases i <;> rfl

theorem derivative_square (x : C₀ k (O₀).glued) :
    δ (Ω₁).glued (differentiatePair k x) = derivative k (meet k) (δ (O₀).glued x) := by
  change res (Ω₁).glued inf_le_left (derivative k _ x.1) -
      res (Ω₁).glued inf_le_right (derivative k _ x.2) =
    derivative k (meet k) (res (O₀).glued inf_le_left x.1 - res (O₀).glued inf_le_right x.2)
  rw [map_sub]
  exact congrArg₂ (· - ·)
    (derivative_res k (homOfLE (show meet k ≤ chart k Side.zero from inf_le_left)) x.1).symm
    (derivative_res k (homOfLE (show meet k ≤ chart k Side.infinity from inf_le_right)) x.2).symm

private theorem on_top (i : Side.{u}) (x : Cech.Chart k i) :
    (τ i).app ⊤ x = DeRham.localD k i x := by
  let f := Sections.coordinate k i x
  have h : Equalizer.polynomial k i f = x :=
    (Sections.coordinate k i).injective (Sections.coordinate_polynomial k i f)
  refine (congrArg ((τ i).app ⊤) h.symm).trans ?_
  refine (on_numerator (chartDer k i) ⊤ f).trans ?_
  exact (Sections.coordinate k i).injective
    ((Sections.coordinate_polynomial k i (affineD k i f)).trans (DeRham.localD_apply k i x).symm)

private theorem on_chart (i : Side.{u}) (x : Cech.Chart k i) :
    (τ i).app (chart k i) (chartRes k i x) = chartRes k i (DeRham.localD k i x) :=
  ((τ i).res (homOfLE (show chart k i ≤ ⊤ from le_top)) x).trans
    (congrArg (chartRes k i) (on_top k i x))

theorem chart_comparison (x : C₀ k (O₀).glued) :
    readPair k (FormSum.signedLine k) (differentiatePair k x) =
      DeRham.chartD k (readPair k (functionLine k) x) := by
  have h (i : Side.{u}) :
      coord k (readPair k (FormSum.signedLine k) (differentiatePair k x)) i =
        DeRham.localD k i (coord k (readPair k (functionLine k) x) i) := by
    apply (chartRes k i).injective
    rw [read_proj _ _ (form_proj k), ← on_chart k, read_proj _ _ (function_proj k),
      derivative_at]
    exact derivative_chart k _ _ _
  exact Prod.ext (h Side.zero) (h Side.infinity)

theorem edge_comparison (x : C₁ k (O₀).glued) :
    readEdge k (FormSum.signedLine k) (derivative k (meet k) x) =
      DeRham.overlapD k (readEdge k (functionLine k) x) := by
  obtain ⟨y, hy⟩ := DeRham.functions_surjective k (readEdge k (functionLine k) x)
  obtain ⟨z, rfl⟩ := (readPair k (functionLine k)).surjective y
  have h : δ (O₀).glued z = x := (readEdge k (functionLine k)).injective
    ((read_square k _ z).trans hy)
  rw [← h, ← derivative_square, read_square, chart_comparison, DeRham.square, read_square]

end
end GLC1.ProjectiveLine.RegularDR
