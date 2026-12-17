import GLCProjectiveZeroGlued
import GLCProjectiveRGammaProjective

/-! The additive de Rham complex on the given projective line. Its two-open replacement is bounded and termwise Γ-acyclic via the twist presentations. -/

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

open TopologicalSpace

def differential : F ⟶ G :=
  ⟨{ app := fun U => AddCommGrp.ofHom (derivative k U.unop)
     naturality := by
       intro U V i
       apply ConcreteCategory.hom_ext
       exact fun x => derivative_res k i.unop x }⟩

def original := source U₀ U₁ (differential k)
def replacement := target U₀ U₁ (differential k)
def augment : original k ⟶ replacement k := augmentation U₀ U₁ (differential k)

theorem rows_exact : (row U₀ U₁ F).ShortExact ∧ (row U₀ U₁ G).ShortExact :=
  ⟨row_exact _ (covers k), row_exact _ (covers k)⟩

theorem augment_quasi : QuasiIso (augment k) :=
  quasiIso U₀ U₁ (differential k) (covers k)

theorem chart_below {M : (Z).Modules} {z : ℤ} (e : M ≅ Equalizer.sheaf k z) (i : Side.{u}) :
    Below (underlying M) (Pushed.chart k i) := by
  let E := SheafOfModules.toSheaf (Z).ringCatSheaf
  apply below_of_map (E.map e.hom) _ (twist_below k z i)
  intro W _
  let H := sheafToPresheaf (Opens.grothendieckTopology (Z).carrier) AddCommGrp.{u} ⋙
    (CategoryTheory.evaluation (Opens (Z))ᵒᵖ AddCommGrp.{u}).obj (op W)
  exact ConcreteCategory.bijective_of_isIso (H.map (E.map e.hom))

theorem replacement_good : RGamma.Good (replacement k) := by
  letI := noetherian k
  exact terms_acyclic U₀ U₁ (differential k)
    (chart_below k (Pushed.functionLine k) .zero)
    (chart_below k (Pushed.functionLine k) .infinity)
    (chart_below k (FormSum.signedLine k) .zero)
    (chart_below k (FormSum.signedLine k) .infinity)

theorem bound : (replacement k).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  exact fun i hi => bounded U₀ U₁ (differential k) i (.inl hi)

end
end GLC1.ProjectiveLine.RegularDR
