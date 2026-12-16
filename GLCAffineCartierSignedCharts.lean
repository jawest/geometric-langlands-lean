import GLCAffineCartierSignedIso

/-!
# The two pulled-back Cartier frames

The earlier polynomial Kähler chart maps use dX and −dY. The comparison
returns dX and dY, with a second minus sign on the infinity chart.
-/

open CategoryTheory Opposite AlgebraicGeometry
open GLCSchemeModulePullback GLCSchemeModuleComposition
open GLC1.ProjectiveLine
open GLC1.ProjectiveLine.TwoChart (Side model chartMap)
namespace GLCAffineCartier.Signed
open GLCAffineCartier.Forms (functions line omega projection changeFrame)
open Geometry
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

variable (k : Type u) [Field k]
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity
local notation "H" => intersection k
local notation "a₀" => pullUnitIso (zeroMap k)
local notation "a₁" => pullUnitIso (infinityMap k)

def zeroChart : (pull j₀).obj (omega k) ≅ functions (line k) :=
  leftIso H (a₀ ≪≫ changeFrame k) a₁

def infinityChart : (pull j₁).obj (omega k) ≅ functions (line k) :=
  rightIso H (a₀ ≪≫ changeFrame k) a₁

private theorem frame_square {X Z : Scheme.{u}} (j : X ⟶ Z) {M N : Z.Modules}
    {A B : X.Modules} (m : M ⟶ N) (s : A ≅ B)
    (e : (pull j).obj M ≅ A) (d : (pull j).obj N ≅ B)
    (l : M ⟶ (push j).obj A) (r : N ⟶ (push j).obj B)
    (he : (schemeAdj j).homEquiv _ _ e.hom = l)
    (hd : (schemeAdj j).homEquiv _ _ d.hom = r)
    (h : m ≫ r = l ≫ (push j).map s.hom) :
    (pull j).map m ≫ d.hom = e.hom ≫ s.hom := by
  apply ((schemeAdj j).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, he, hd, h]

theorem zero_frame :
    (pull j₀).map (canonicalIso k).hom ≫ (zeroChart k).hom =
      (Charts.zeroIso k (-2)).hom ≫ (frame k).hom :=
  frame_square j₀ (comparison k) (frame k) (Charts.zeroIso k (-2)) (zeroChart k)
    (Equalizer.left k (-2)) (projection k Side.zero) (Charts.zero_adjoint k (-2))
    (((schemeAdj j₀).homEquiv _ _).apply_symm_apply (projection k Side.zero)) (first_projection k)

theorem infinity_frame :
    (pull j₁).map (canonicalIso k).hom ≫ (infinityChart k).hom =
      (Charts.infinityIso k (-2)).hom ≫ (-frame k).hom :=
  frame_square j₁ (comparison k) (-frame k) (Charts.infinityIso k (-2)) (infinityChart k)
    (Equalizer.right k (-2)) (projection k Side.infinity) (Charts.infinity_adjoint k (-2))
    (((schemeAdj j₁).homEquiv _ _).apply_symm_apply (projection k Side.infinity)) (second_projection k)

theorem zero_kaehler :
    (pull j₀).map (canonicalIso k).hom ≫ (zeroChart k).hom =
      (GLC1.ProjectiveLine.Forms.zeroChart k).hom ≫
        (GLC1.ProjectiveLine.Forms.chartFrame k Side.zero).hom ≫ (frame k).hom := by
  rw [zero_frame, GLC1.ProjectiveLine.Forms.zeroChart, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc]

theorem infinity_kaehler :
    (pull j₁).map (canonicalIso k).hom ≫ (infinityChart k).hom =
      (GLC1.ProjectiveLine.Forms.infinityChart k).hom ≫
        (GLC1.ProjectiveLine.Forms.chartFrame k Side.infinity).hom ≫ (-frame k).hom := by
  rw [infinity_frame, GLC1.ProjectiveLine.Forms.infinityChart, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc]

end
end GLCAffineCartier.Signed
