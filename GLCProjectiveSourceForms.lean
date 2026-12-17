import GLCProjectiveSourcePush
import GLCProjectiveAugmentSign

/-! The original additive differential on arbitrary opens and its augmented resolution, before application of any direct image. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Original
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open Augmentation Cohomology TopologicalSpace AlgebraicGeometry TwoChart
variable (k : Type u) [Field k] (p : ℕ) [NeZero p] [CharP k p]
local notation "Z" => model k
local notation "P" => Global.power k p
local notation "O" => Direct.downstairs k 1
local notation "Ω" => Direct.downstairs k Polynomial.X
local notation "U₀" => Pushed.chart k Side.zero
local notation "U₁" => Pushed.chart k Side.infinity
abbrev inverseOpen (i : Side.{u}) := (P) ⁻¹ᵁ (Pushed.chart k i)

local notation "A" => inverseOpen k p Side.zero
local notation "B" => inverseOpen k p Side.infinity

def differential : underlying (O).glued ⟶ underlying (Ω).glued :=
  ⟨{ app := fun U => AddCommGrp.ofHom (Global.derivative k p U.unop)
     naturality := by
       intro U V i
       apply ConcreteCategory.hom_ext
       exact fun x => Global.derivative_res k p i.unop x }⟩

theorem pushed_differential :
    (direct (P).base).map (differential k p) = abMap (Global.pushD k p) := by
  ext U x
  exact (Global.pushD_app k p U.unop x).symm

def original := source A B (differential k p)
def replacement := target A B (differential k p)
def augment : original k p ⟶ replacement k p := augmentation A B (differential k p)

theorem augment_quasi : QuasiIso (augment k p) := by
  apply quasiIso
  change (P) ⁻¹ᵁ (U₀ ⊔ U₁) = ⊤
  rw [covers]
  rfl

omit [CharP k p] in
theorem chart_below {M : (Z).Modules} {z : ℤ} (e : M ≅ Equalizer.sheaf k z) (i : Side.{u}) :
    Below (underlying M) ((P) ⁻¹ᵁ (Pushed.chart k i)) := by
  let E := SheafOfModules.toSheaf (Z).ringCatSheaf
  change Below _ ((P) ⁻¹ᵁ (chartMap k i).opensRange)
  rw [PowerCover.chart_preimage]
  apply below_of_map (E.map e.hom) _ (twist_below k z i)
  intro W _
  let H := sheafToPresheaf (Opens.grothendieckTopology (Z).carrier) AddCommGrp.{u} ⋙
    (CategoryTheory.evaluation (Opens (Z))ᵒᵖ AddCommGrp.{u}).obj (op W)
  exact ConcreteCategory.bijective_of_isIso (H.map (E.map e.hom))

theorem replacement_good : RGamma.Good (replacement k p) := by
  letI := noetherian k
  exact terms_acyclic A B (differential k p)
    (chart_below k p (Pushed.functionLine k) .zero)
    (chart_below k p (Pushed.functionLine k) .infinity)
    (chart_below k p (FormSum.signedLine k) .zero)
    (chart_below k p (FormSum.signedLine k) .infinity)

theorem bound : (replacement k p).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  exact fun i hi => bounded A B (differential k p) i (.inl hi)

theorem original_bound : (original k p).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  rintro (_ | _) hi
  · exact (not_lt_of_ge (Int.ofNat_nonneg _) hi).elim
  · exact isZero_zero _

end
end GLC1.ProjectiveLine.Cartier.Original
