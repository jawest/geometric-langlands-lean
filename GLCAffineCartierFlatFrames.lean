import GLCAffineCartierFlatTransition

/-! Arbitrary p-flat operators on the chart pullbacks have horizontal
affine presentations as soon as the underlying modules have presentations.
The compatibility check below only uses the transition read from those
presentations, with no gluing isomorphism supplied. -/

open GLCAffineOperator
open GLC1.ProjectiveLine.Charts (onOverlap)
open CategoryTheory AlgebraicGeometry ModuleCat Polynomial GLCSchemeModulePullback
open GLC1.ProjectiveLine.TwoChart (model chartMap Side)
namespace GLCAffineCartier.Recovery
open Regular Geometry Punctured TwoChart Descent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]

section
variable {F : (Spec (.of k[X])).Modules}
  (A : ModuleCat.{u} k[X]) (a : F ≅ tilde A) (L : FlatChart k p F)

def readChart : Chart (diffOpen k p) :=
  canonicalChart (diffOpen k p) (readDifferential A (liftChart a.symm L))

theorem chart_flat :
    Horizontal L.D (chartAction (readChart A a L)) a.hom := by
  have h := horizontal_comp (transport_inv a.symm L.D)
    (read_sections A (liftChart a.symm L))
  rw [Category.comp_id] at h
  exact h

end

variable {M : (model k).Modules}
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity

theorem flat_charts (hm : OnCharts k M) (s : Side.{u})
    (L : FlatChart k p ((pull (chartMap k s)).obj M)) :
    ∃ (C : Chart (diffOpen k p))
      (a : (pull (chartMap k s)).obj M ≅ chartSheaf (forgetChart C)),
      Horizontal L.D (chartAction C) a.hom := by
  obtain ⟨A, ⟨a⟩⟩ := hm s
  exact ⟨readChart A a L, a, chart_flat A a L⟩

variable (C D : Chart (baseOpen k))
  (a : (pull (chartMap k Side.zero)).obj M ≅ chartSheaf C)
  (b : (pull (chartMap k Side.infinity)).obj M ≅ chartSheaf D)

local notation "i₀" => zeroMap k
local notation "i₁" => infinityMap k
local notation "ι" => (zeroMap k ≫ chartMap k Side.zero)

theorem assembled_frames :
    ∃ (e : inverted D ≃ₗ[AwayX k] laurentModule C)
      (f : M ≅ sheaf (pair C D e)),
      (pull j₀).map f.hom ≫ (recoverZero (pair C D e)).hom = a.hom ∧
      (pull j₁).map f.hom ≫ (recoverInfinity (pair C D e)).hom = b.hom := by
  obtain ⟨e, he⟩ := read_frames C D (N := (pull ι).obj M)
    (onOverlap j₀ i₀ ι rfl a) (onOverlap j₁ i₁ ι (intersection k).w.symm b)
  obtain ⟨f, h₀, h₁⟩ := fromFrames (pair C D e) (M := M) a b he
  exact ⟨e, f, h₀, h₁⟩

end
end GLCAffineCartier.Recovery
