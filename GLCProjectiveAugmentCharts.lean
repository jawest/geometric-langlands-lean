import GLCProjectiveAugmentPairs
import GLCProjectiveCartierTotalComparison

/-! Acyclicity on the actual chart opens for the two ordinary direct images. The power map preserves both opens. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Augmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open TopologicalSpace Cohomology
open AlgebraicGeometry TwoChart GLCSchemeModulePullback
open scoped Pushed
variable (k : Type u) [Field k]
local notation "Z" => model k
local notation "U₀" => Pushed.chart k Side.zero
local notation "U₁" => Pushed.chart k Side.infinity

theorem covers : U₀ ⊔ U₁ = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i, y, hy⟩ := chartMap_cover k x
  cases i
  · exact Or.inl ⟨y,hy⟩
  · exact Or.inr ⟨y,hy⟩

theorem twist_below (z : ℤ) (i : Side.{u}) :
    Below (underlying (Equalizer.sheaf k z)) (Pushed.chart k i) := by
  let E := SheafOfModules.toSheaf (Z).ringCatSheaf
  apply below_of_map (E.map (Pushed.proj k z i))
  · cases i
    · exact Charts.left_bijective k z
    · exact Charts.right_bijective k z
  · exact fun U V _ _ => chart_pairs k i U V

variable (p : ℕ) [NeZero p]

theorem power_below {M : (Z).Modules} {z : ℤ} (e : M ≅ Equalizer.sheaf k z) (i : Side.{u}) :
    Below (underlying ((push (Global.power k p)).obj M)) (Pushed.chart k i) := by
  let P := Global.power k p
  let E := SheafOfModules.toSheaf (Z).ringCatSheaf
  have h : Below (underlying M) (Pushed.chart k i) :=
    below_of_map (E.map e.hom) (fun W _ => by
      let A := sheafToPresheaf (Opens.grothendieckTopology (Z).carrier) AddCommGrp.{u} ⋙
        (CategoryTheory.evaluation (Opens (Z))ᵒᵖ AddCommGrp.{u}).obj (op W)
      exact ConcreteCategory.bijective_of_isIso (A.map (E.map e.hom))) (twist_below k z i)
  intro U V u v
  exact h (P ⁻¹ᵁ U) (P ⁻¹ᵁ V)
    ((P.preimage_le_preimage_of_le u).trans (PowerCover.chart_preimage k p i).le)
    ((P.preimage_le_preimage_of_le v).trans (PowerCover.chart_preimage k p i).le)

theorem functions (i : Side.{u}) :
    Below (underlying (Global.term k p 1)) (Pushed.chart k i) :=
  power_below k p (Pushed.functionLine k) i

theorem forms (i : Side.{u}) :
    Below (underlying (Global.term k p Polynomial.X)) (Pushed.chart k i) :=
  power_below k p (FormSum.signedLine k) i

end
end GLC1.ProjectiveLine.Cartier.Augmentation
