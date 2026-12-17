import GLCProjectiveZeroClasses

/-! Concrete formulas for both ends of the section comparison. The unit evaluates an actual global section at the origin, and the inverse comparison lifts dX/X. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.RegularDR
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open AlgebraicGeometry TwoChart Cartier Cartier.Direct Cartier.Augmentation Cohomology
variable (k : Type u) [Field k]
local notation "Z" => model k
local notation "U₀" => Pushed.chart k Side.zero
local notation "U₁" => Pushed.chart k Side.infinity
local notation "O₀" => downstairs k 1
local notation "Ω₁" => downstairs k Polynomial.X
local notation "F" => underlying (Data.glued O₀)
local notation "G" => underlying (Data.glued Ω₁)
local notation "r₀" => rows U₀ U₁ (differential k)
local notation "T" => total r₀
local notation "f₀" => Pushed.functionLine k
local notation "ω₁" => FormSum.signedLine k
local notation "S" => ShortComplex.map (DeRham.total k) (forgetK k)

open scoped Pushed Cech
local notation "E" => globalSections k

theorem restrict_pair {Y : TopCat.{u}} (N : Ab Y) (U V : TopologicalSpace.Opens Y)
    (x : Cohomology.Global N) :
    Augmentation.readPair N U V (app (row U V N).f ⊤ x) =
      (res N (show U ≤ ⊤ from le_top) x, res N (show V ≤ ⊤ from le_top) x) := by
  apply Prod.ext
  · change readCut N U (app ((row U V N).f ≫ biprod.fst) ⊤ x) = _
    rw [show (row U V N).f ≫ biprod.fst = restrict N U from biprod.lift_fst _ _]
    exact res_res N (show U ≤ ⊤ ⊓ U from le_inf le_top le_rfl) inf_le_left x
  · change readCut N V (app ((row U V N).f ≫ biprod.snd) ⊤ x) = _
    rw [show (row U V N).f ≫ biprod.snd = restrict N V from biprod.lift_snd _ _]
    exact res_res N (show V ≤ ⊤ ⊓ V from le_inf le_top le_rfl) inf_le_left x

def chartValues (x : Cohomology.Global F) : DeRham.Pairs k :=
  readPair k f₀ (res F (show U₀ ≤ ⊤ from le_top) x, res F (show U₁ ≤ ⊤ from le_top) x)

theorem unit_pair (x : Cohomology.Global F) :
    ((E).map (augment k) ≫ (signedChain k).hom).f 0 x = chartValues k x :=
  congrArg (readPair k f₀) (restrict_pair F U₀ U₁ x)

theorem unit_origin (x : Cohomology.Global F) :
    ((E).map (augment k) ≫ readout k).f 0 x =
      (Sections.coordinate k Side.zero (chartValues k x).1).coeff 0 :=
  congrArg (Rigid.atZero k) (unit_pair k x)

def resolvedLog : ((E).obj (replacement k)).X 2 :=
  (signedChain k).inv.f 2 (DeRham.dlog k)

theorem resolved_log : (signedChain k).hom.f 2 (resolvedLog k) = DeRham.dlog k :=
  (last k).apply_symm_apply (DeRham.dlog k)

theorem resolved_trace : (readout k).f 2 (resolvedLog k) = (1 : k) :=
  (congrArg (DeRham.residue k) (resolved_log k)).trans (DeRham.residue_dlog k)

end
end GLC1.ProjectiveLine.RegularDR
