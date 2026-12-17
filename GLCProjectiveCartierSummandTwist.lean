import GLCProjectiveCartierSummandBoundary

/-! The same equalizer sheaves as in the global sections calculation.
Transport the two arrows into the shared Laurent frame. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback
namespace GLC1.ProjectiveLine.Cartier.PowerSum
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 480000
open TwoChart Direct PowerCover
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ)
local notation "L₀" => LaurentPolynomial k
local notation "W" => Spec (CommRingCat.of L₀)
local notation "A" => Spec (CommRingCat.of k[X])
local notation "Z" => model k
local notation "ι" i => chartMap k i
local notation "j" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing k i)))
local notation "l₀" => (j Side.zero) ≫ ι Side.zero
local notation "𝒪₁" B => SheafOfModules.unit (Scheme.ringCatSheaf B)
open GLCAffineCartier.Signed GLCSchemeModuleScalar
open GLCSchemeModuleComposition
local notation "p₀" => Twist.projection k Side.zero
local notation "p₁" => Twist.projection k Side.infinity
local notation "l₁" => Equalizer.inclusion k
local notation "D" i => mode k p i
local notation "δ" => GLCAffineCartier.Signed.edge

private theorem unscaled :
    Equalizer.fromZero k ≫ (push l₁).map (Twist.trivial p₀).hom =
      (push (ι Side.zero)).map (frame k).hom ≫ δ (ι Side.zero) p₀ l₁ rfl := by
  unfold Equalizer.fromZero
  rw [boundary_post, Category.id_comp]
  exact boundary_frame _ _ _ _ (frame k).hom

private theorem scaled (z : ℤ) :
    Equalizer.fromInfinity k z ≫ (push l₁).map (Twist.trivial p₀).hom =
      (push (ι Side.infinity)).map (frame k).hom ≫
        δ (ι Side.infinity) p₁ l₁ (Twist.intersection k).w.symm ≫
        (push l₁).map (scalar (Twist.power k z)) := by
  unfold Equalizer.fromInfinity
  rw [boundary_post, Twist.change_frame, ← boundary_post, ← Category.assoc]
  exact congrArg (· ≫ (push l₁).map (scalar (Twist.power k z)))
    (boundary_frame (ι Side.infinity) p₁ l₁ (Twist.intersection k).w.symm (frame k).hom)

private theorem scalar_one {B : Scheme.{u}} :
    scalar (1 : Γ(B, ⊤)) = 𝟙 (𝒪₁ B) := by
  apply ((𝒪₁ B).unitHomEquiv.trans (sectionsTop _)).injective
  exact scalar_atOne _

theorem transport_left_at (z : ℤ) :
    Equalizer.fromZero k ≫ (transport k).hom = (modeAt k z).boundary Side.zero := by
  change Equalizer.fromZero k ≫ (push l₁).map (Twist.trivial p₀).hom ≫
    δ l₁ (overlap k).hom (l₀) (overlap_map k) = _
  rw [← Category.assoc, unscaled, Category.assoc, edge_comp _ _ _ _ _ _ _ (overlap_zero k)
    _ (Global.common_chart k Side.zero), mode_boundary_at, edgeDegree, LaurentPolynomial.T_zero]
  have e : (StructureSheaf.toOpen L₀ ⊤ (1 : L₀) : Γ(W, ⊤)) = 1 :=
    map_one (StructureSheaf.toOpen L₀ ⊤).hom
  rw [e, scalar_one, (push (l₀)).map_id, Category.comp_id]

theorem transport_right_at (z : ℤ) (hz : z ≤ 0) :
    Equalizer.fromInfinity k z ≫ (transport k).hom = (modeAt k z).boundary Side.infinity := by
  change Equalizer.fromInfinity k z ≫ (push l₁).map (Twist.trivial p₀).hom ≫
    δ l₁ (overlap k).hom (l₀) (overlap_map k) = _
  rw [← Category.assoc, scaled, Category.assoc, Category.assoc, edge_scalar,
    ← Category.assoc (δ _ _ _ _), edge_comp _ _ _ _ _ _ _ (overlap_infinity k)
      _ (Global.common_chart k Side.infinity), overlap_scalar_at k z hz, mode_boundary_at, edgeDegree]


def twistIso (z : ℤ) (hz : z ≤ 0) : Equalizer.sheaf k z ≅ (modeAt k z).glued :=
  ((Equalizer.square k z).of_iso (fst' := Equalizer.left k z) (snd' := Equalizer.right k z) (Iso.refl _) (Iso.refl _) (Iso.refl _) (transport k)
    (by simp) (by simp) ((transport_left_at k z).trans (Category.id_comp _).symm)
    ((transport_right_at k z hz).trans (Category.id_comp _).symm)).isoPullback

theorem transport_left (i : Fin p) :
    Equalizer.fromZero k ≫ (transport k).hom = (D i).boundary Side.zero :=
  transport_left_at k (weight p i)

theorem transport_right (i : Fin p) :
    Equalizer.fromInfinity k (weight p i) ≫ (transport k).hom = (D i).boundary Side.infinity :=
  transport_right_at k (weight p i) (by unfold weight; split <;> decide)

abbrev line (i : Fin p) := Equalizer.sheaf k (weight p i)

theorem line_square (i : Fin p) :
    IsPullback (Equalizer.left k (weight p i)) (Equalizer.right k (weight p i))
      ((D i).boundary Side.zero) ((D i).boundary Side.infinity) :=
  (Equalizer.square k (weight p i)).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (transport k)
    (by simp) (by simp) ((transport_left k p i).trans (Category.id_comp _).symm)
    ((transport_right k p i).trans (Category.id_comp _).symm)

def lineIso (i : Fin p) : line k p i ≅ (D i).glued :=
  twistIso k (weight p i) (by unfold weight; split <;> decide)

end
end GLC1.ProjectiveLine.Cartier.PowerSum
