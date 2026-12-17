import GLCAffineCartierOverlapIso

/-! An actual sheaf isomorphism on the overlap determines matching
module data. The comparisons of that pair recover the given isomorphism
with the direction from the infinity chart to the zero chart. -/

open CategoryTheory AlgebraicGeometry Opposite Polynomial GLCAffineOperator
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineTildeHomUnique
open GLC1.ProjectiveLine.TwoChart (model chartMap Side)
open GLC1.ProjectiveLine.Charts (onOverlap)
namespace GLCAffineCartier.Recovery
open TwoChart Punctured Geometry Descent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

variable {k : Type u} [Field k] (C D : Chart (baseOpen k))
local notation "p₀" => zeroMap k
local notation "p₁" => infinityMap k
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity
local notation "ι" => (zeroMap k ≫ chartMap k Side.zero)
local notation "H" => intersection k

theorem transition_exists
    (t : (pull p₁).obj (chartSheaf D) ≅ (pull p₀).obj (chartSheaf C)) :
    ∃ e : inverted D ≃ₗ[AwayX k] laurentModule C,
      t.hom ≫ (zeroFrame (pair C D e)).hom = (infinityFrame (pair C D e)).hom := by
  obtain ⟨z, hz⟩ := zeroIso_exists C
  obtain ⟨e, he⟩ := read_infinity C D (t ≪≫ z)
  let P := pair C D e
  have eq : (zeroFrame P).hom = z.hom := by
    apply ((schemeAdj p₀).homEquiv _ _).injective
    apply hom_ext_of_numerator C.affine
    intro x
    exact ((zero_comparison P).choose_spec x).trans (hz x).symm
  refine ⟨e, ?_⟩
  change t.hom ≫ (zeroFrame P).hom = (infinityFrame P).hom
  rw [eq]
  apply ((schemeAdj p₁).homEquiv _ _).injective
  apply hom_ext_of_numerator D.affine
  intro x
  exact (he x).trans ((infinity_comparison P).choose_spec x).symm

variable {M : (model k).Modules}
  (a : (pull (chartMap k Side.zero)).obj M ≅ chartSheaf C)
  (b : (pull (chartMap k Side.infinity)).obj M ≅ chartSheaf D)

private theorem align {X : Scheme.{u}} {L A B N : X.Modules}
    (f : L ≅ A) (g : L ≅ B) (u : A ≅ N) (v : B ≅ N)
    (h : (g.symm ≪≫ f).hom ≫ u.hom = v.hom) :
    f.hom ≫ u.hom = g.hom ≫ v.hom := by
  rw [← h, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

theorem read_frames {N : (Spec (CommRingCat.of (AwayX k))).Modules}
    (f : N ≅ (pull p₀).obj (chartSheaf C)) (g : N ≅ (pull p₁).obj (chartSheaf D)) :
    ∃ e : inverted D ≃ₗ[AwayX k] laurentModule C,
      f.hom ≫ (zeroFrame (pair C D e)).hom = g.hom ≫ (infinityFrame (pair C D e)).hom := by
  obtain ⟨e, he⟩ := transition_exists C D (g.symm ≪≫ f)
  exact ⟨e, align f g (zeroFrame (pair C D e)) (infinityFrame (pair C D e)) he⟩

abbrev firstFrame : (pull ι).obj M ≅ (pull p₀).obj (chartSheaf C) :=
  onOverlap j₀ p₀ ι rfl a

abbrev secondFrame : (pull ι).obj M ≅ (pull p₁).obj (chartSheaf D) :=
  onOverlap j₁ p₁ ι (H).w.symm b

def coordinates : inverted D ≃ₗ[AwayX k] laurentModule C :=
  Exists.choose (read_frames C D (N := (pull ι).obj M) (firstFrame C a) (secondFrame D b))

def matching : Modules k := pair C D (coordinates C D a b)

theorem matching_frame :
    (firstFrame C a).hom ≫ (zeroFrame (matching C D a b)).hom =
      (secondFrame D b).hom ≫ (infinityFrame (matching C D a b)).hom :=
  Exists.choose_spec (read_frames C D (N := (pull ι).obj M) (firstFrame C a) (secondFrame D b))

end
end GLCAffineCartier.Recovery
