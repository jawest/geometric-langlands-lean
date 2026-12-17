import GLCProjectiveCartierSummandMaps
import GLCAffineCartierTwistSquare
import GLCAffineCartierPatchIso

/-! Compare the two scheme presentations of the intersection, and
transport the actual equalizer boundaries to the Laurent open. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback
namespace GLC1.ProjectiveLine.Cartier.PowerSum
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart Direct PowerCover
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ) [NeZero p]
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

def overlap : W ≅ (Overlap.punctured k).toScheme :=
  (Global.laurentSquare k).isoPullback ≪≫ (Twist.intersection k).isoPullback.symm

theorem overlap_zero : (overlap k).hom ≫ p₀ = j Side.zero := by
  rw [overlap, Iso.trans_hom, Iso.symm_hom, Category.assoc, IsPullback.isoPullback_inv_fst,
    IsPullback.isoPullback_hom_fst]

theorem overlap_infinity : (overlap k).hom ≫ p₁ = j Side.infinity := by
  rw [overlap, Iso.trans_hom, Iso.symm_hom, Category.assoc, IsPullback.isoPullback_inv_snd,
    IsPullback.isoPullback_hom_snd]

theorem overlap_map : (overlap k).hom ≫ l₁ = l₀ := by
  unfold Equalizer.inclusion
  rw [← Category.assoc, overlap_zero]

theorem overlap_scalar_at (z : ℤ) (hz : z ≤ 0) :
    (overlap k).hom.appTop (Twist.power k z) = StructureSheaf.toOpen L₀ ⊤ (T z) := by
  let f := (X : k[X]) ^ (-z).toNat
  have hf : Forms.chartRing k Side.infinity f = T z := by
    change LaurentPolynomial.invert (toLaurent ((X : k[X]) ^ (-z).toNat)) = T z
    rw [toLaurent_X_pow, LaurentPolynomial.invert_T, Int.toNat_of_nonneg (by omega), neg_neg]
  have e : Twist.power k z =
      (p₁).appTop ((Scheme.ΓSpecIso (.of k[X])).inv f) := by
    apply (Twist.coeff k).injective
    rw [Twist.power, RingEquiv.apply_symm_apply, Forms.projection_coordinate, hf]
  rw [e, ← CommRingCat.comp_apply, ← Scheme.comp_appTop, overlap_infinity, ← hf]
  exact Direct.pull_const (Forms.chartRing k Side.infinity).toRingHom ⊤ f

omit [NeZero p] in
theorem overlap_scalar (i : Fin p) :
    (overlap k).hom.appTop (Twist.power k (weight p i)) =
      StructureSheaf.toOpen L₀ ⊤ (T (weight p i)) :=
  overlap_scalar_at k _ (by unfold weight; split <;> decide)

theorem edge_eq {B C S : Scheme.{u}} (i : B ⟶ C) (f : S ⟶ B) :
    GLCAffineCartier.Signed.edge i f (f ≫ i) rfl = (push i).map (toPushUnit f) := by
  change (push i).map ((schemeAdj f).homEquiv _ _ (pullUnitIso f).hom) = _
  rw [show (schemeAdj f).homEquiv _ _ (pullUnitIso f).hom = toPushUnit f from
    pullUnitIso_transpose f]

private theorem unit_iso {S B : Scheme.{u}} (f : S ⟶ B) [IsIso f] :
    IsIso (toPushUnit f) := by
  let c : GLCAffineCartier.Forms.Patches B :=
    ⟨fun _ => True, fun _ _ => trivial, fun x => ⟨⊤, trivial, trivial⟩⟩
  apply patch_iso c
  intro V _
  letI := f.isIso_app V (by rw [Scheme.Hom.opensRange_of_isIso]; exact le_top)
  change Function.Bijective (fun x : Γ(B, V) => ((toPushUnit f).val.app (op V) x : Γ(S, f ⁻¹ᵁ V)))
  simp only [toPushUnit_app]
  exact ConcreteCategory.bijective_of_isIso (f.app V)

private theorem edge_iso {S B C : Scheme.{u}} (i : B ⟶ C) (f : S ⟶ B) [IsIso f]
    (l : S ⟶ C) (e : f ≫ i = l) : IsIso (GLCAffineCartier.Signed.edge i f l e) := by
  subst l
  rw [edge_eq]
  haveI := unit_iso f
  exact ((push i).mapIso (asIso (toPushUnit f))).isIso_hom

def transport : Equalizer.overlapPush k ≅ (push (l₀)).obj (𝒪₁ W) :=
  haveI := edge_iso l₁ (overlap k).hom (l₀) (overlap_map k)
  (push l₁).mapIso (Twist.trivial p₀) ≪≫
    asIso (GLCAffineCartier.Signed.edge l₁ (overlap k).hom (l₀) (overlap_map k))

end
end GLC1.ProjectiveLine.Cartier.PowerSum
