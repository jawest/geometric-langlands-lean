import GLCProjectiveCartierTotalDerivative
import GLCProjectiveCartierTotalGroups

/-! The ordinary pushed Čech total is isomorphic to the existing signed Čech–de Rham short complex. Both calculations concern this cover. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
namespace GLC1.ProjectiveLine.Cartier.Pushed
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart
variable (k : Type u) [Field k]
local notation "Z" => model k

variable (p : ℕ) [NeZero p] [CharP k p]
local notation "D" => Global.pushD k p
local notation "a₀" => readPair k p (functionLine k)
local notation "a₁" => readPair k p (FormSum.signedLine k)
local notation "b₀" => readEdge k p (functionLine k)
local notation "b₁" => readEdge k p (FormSum.signedLine k)

def comparison : pushedTotal k p ≅ DeRham.total k :=
  ShortComplex.isoMk (a₀).toModuleIso ((b₀).prodCongr (a₁)).toModuleIso (b₁).toModuleIso
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact Prod.ext (read_square k p (functionLine k) x).symm (chart_comparison k p x).symm)
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change Cech.sectionDifference k (-2) (a₁ x.2) - DeRham.overlapD k (b₀ x.1) =
        b₁ (δ _ x.2 - edge D x.1)
      rw [map_sub, read_square, edge_comparison])

def constants : k ≃ₗ[k] LinearMap.ker (d₀ D) :=
  degreeZero (contraction k p)

theorem middle_exact : (pushedTotal k p).Exact := exact_middle (contraction k p)

def traceResidue :
    (C₁ k (Global.term k p X) ⧸ LinearMap.range (d₁ D)) ≃ₗ[k] k :=
  degreeTwo (contraction k p)

theorem trace_generator :
    traceResidue k p (Submodule.Quotient.mk (generator (contraction k p))) = 1 :=
  degreeTwo_generator (contraction k p)

end
end GLC1.ProjectiveLine.Cartier.Pushed
