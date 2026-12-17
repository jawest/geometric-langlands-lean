import GLCProjectiveZeroCovariance

/-! In the dX and −dY frames the restriction on coefficients multiplies by the respective coordinate before passing to dX/X. -/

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
open GLCAffineTildeHomUnique KaehlerDifferential

def chartDer (i : Side.{u}) : Derivation k k[X] k[X] :=
  (Forms.frame k i).compDer (D k k[X])

def logDer : Derivation k L₀ L₀ :=
  ((LinearMap.mulRight L₀ (LaurentPolynomial.T 1)).comp
    (Forms.laurentFrame k).toLinearMap).compDer (D k L₀)

def onChart (i : Side.{u}) : SectionOp (ordinary k[X]).sheaf := affine (chartDer k i)

def onCommon : SectionOp (ordinary L₀).sheaf := affine (logDer k)

private theorem ordinary_res (t : k[X]) (i : Side.{u}) (m : k[X]) :
    ((downstairs k t).restrict i).val.app (op ⊤) (numerator (ModuleCat.of k[X] k[X]) ⊤ m) =
      numerator (ModuleCat.of L₀ L₀) ⊤ (Forms.chartRing k i (m * t)) :=
  Frame.edge_section _ (U := (downstairs k t).chart) (T := (downstairs k t).common)
    ((downstairs k t).res i) m

theorem onChart_res (i : Side.{u}) (U : (A).Opens) (x : Sec (ordinary k[X]).sheaf U) :
    ((downstairs k X).restrict i).val.app (op U) ((onChart k i).app U x) =
      (onCommon k).app ((j i) ⁻¹ᵁ U)
        (((downstairs k 1).restrict i).val.app (op U) x) := by
  refine numerator_square (ModuleCat.of k[X] k[X]) (onChart k i)
    ((onCommon k).direct (j i)) ((downstairs k 1).restrict i)
    ((downstairs k X).restrict i) (affine_order (chartDer k i))
    (direct_order (affine_order (logDer k)) (Forms.chartRing k i).toRingHom) ?_ U x
  intro m
  let f : k[X] := m
  rw [onChart, on_numerator]
  refine (ordinary_res k X i (affineD k i f)).trans ?_
  refine Eq.trans ?_ (congrArg ((onCommon k).app ⊤) (ordinary_res k 1 i f).symm)
  rw [mul_one, affine_square]
  exact (on_numerator (logDer k) ⊤ (Forms.chartRing k i f)).symm

end
end GLC1.ProjectiveLine.RegularDR
