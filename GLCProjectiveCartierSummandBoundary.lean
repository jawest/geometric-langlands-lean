import GLCProjectiveCartierSummandOverlap

/-! Express the mode boundaries using the actual rank-one frame and scalar. -/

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

private theorem scalar_top {B : Scheme.{u}} (r x : Γ(B, ⊤)) :
    (scalar r).val.app (op (⊤ : B.Opens)) x = x * r := by
  rw [scalar_app]
  change x * B.presheaf.map (𝟙 _) r = _
  rw [B.presheaf.map_id]
  rfl

private theorem frame_value (f : k[X]) :
    (frame k).hom.val.app (op ⊤) ((ordinary k[X]).sectionOf f) = StructureSheaf.toOpen k[X] ⊤ f := by
  rw [StructureSheaf.toOpen_eq_const]
  exact GLCAffineTildeUnit.frameIso_fraction (M := ModuleCat.of k[X] k[X])
    (LinearEquiv.refl k[X] k[X]) ⊤ f 1 (fun _ _ => Submonoid.one_mem _)

private theorem common_value (z : ℤ) (f : L₀) :
    (modeAt k z).common.sectionOf f = StructureSheaf.toOpen L₀ ⊤ f := by
  rw [StructureSheaf.toOpen_eq_const]
  exact GLCAffineTildeUnit.sheafIso_fraction ⊤ f 1 (fun _ _ => Submonoid.one_mem _)

theorem restriction_at (z : ℤ) (s : Side.{u}) :
    (modeAt k z).restrict s =
      (frame k).hom ≫ toPushUnit (j s) ≫
        (push (j s)).map (scalar («Z» := W) (StructureSheaf.toOpen L₀ ⊤ (T (edgeDegree z s)))) := by
  apply Frame.ext (U := (modeAt k z).chart)
  intro f
  let r : Γ(W, ⊤) := StructureSheaf.toOpen L₀ ⊤ (T (edgeDegree z s))
  have e := Frame.edge_section _ (U := (modeAt k z).chart) (T := (modeAt k z).common) ((modeAt k z).res s) f
  refine e.trans ?_
  change (modeAt k z).common.sectionOf (Forms.chartRing k s f * T (edgeDegree z s)) =
    (scalar r).val.app (op ⊤) ((toPushUnit (j s)).val.app (op ⊤)
      ((frame k).hom.val.app (op ⊤) ((ordinary k[X]).sectionOf f)))
  rw [common_value, frame_value, toPushUnit_app, scalar_top, Direct.pull_const]
  exact map_mul (StructureSheaf.toOpen L₀ ⊤).hom _ _

private theorem bring_frame {B C S : Scheme.{u}} (l : B ⟶ C) (f : S ⟶ B)
    (t : S ⟶ C) (h : f ≫ l = t) {M : B.Modules} (a : M ⟶ (𝒪₁ B))
    (b : (𝒪₁ S) ⟶ (𝒪₁ S)) :
    bring l f t h (a ≫ toPushUnit f ≫ (push f).map b) =
      (push l).map a ≫ δ l f t h ≫ (push t).map b := by
  subst t
  rw [edge_eq]
  exact ((push l).map_comp _ _).trans
    (congrArg ((push l).map a ≫ ·) ((push l).map_comp (toPushUnit f) ((push f).map b)))

theorem mode_boundary_at (z : ℤ) (s : Side.{u}) :
    (modeAt k z).boundary s = (push (ι s)).map (frame k).hom ≫
      δ (ι s) (j s) (l₀) (Global.common_chart k s) ≫
      (push (l₀)).map (scalar («Z» := W) (StructureSheaf.toOpen L₀ ⊤ (T (edgeDegree z s)))) := by
  have e := congrArg (bring (ι s) (j s) (l₀) (Global.common_chart k s)
    (M := Twist.chartLine k) («D» := 𝒪₁ W)) (restriction_at k z s)
  have h := bring_frame (ι s) (j s) (l₀) (Global.common_chart k s) (frame k).hom
    (scalar («Z» := W) (StructureSheaf.toOpen L₀ ⊤ (T (edgeDegree z s))))
  exact e.trans h

theorem restriction (i : Fin p) (s : Side.{u}) :
    (D i).restrict s =
      (frame k).hom ≫ toPushUnit (j s) ≫
        (push (j s)).map (scalar («Z» := W) (StructureSheaf.toOpen L₀ ⊤ (T (exponent p i s)))) :=
  restriction_at k (weight p i) s

theorem mode_boundary (i : Fin p) (s : Side.{u}) :
    (D i).boundary s = (push (ι s)).map (frame k).hom ≫
      δ (ι s) (j s) (l₀) (Global.common_chart k s) ≫
      (push (l₀)).map (scalar («Z» := W) (StructureSheaf.toOpen L₀ ⊤ (T (exponent p i s)))) :=
  mode_boundary_at k (weight p i) s

end
end GLC1.ProjectiveLine.Cartier.PowerSum
