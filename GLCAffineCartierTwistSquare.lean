import GLCAffineCartierEdges
import GLCAffineCartierSign

/-! The actual twist equalizer in unit frames, transported to Spec k[X,X⁻¹]. -/

open CategoryTheory Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback GLCSchemeModuleScalar
open GLC1.ProjectiveLine
open GLC1.ProjectiveLine.TwoChart (Side model chartMap)
namespace GLCAffineCartier.Signed
open GLCAffineCartier.Forms (functions line changeFrame)
open Geometry
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

variable (k : Type u) [Field k]
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity
local notation "p₀" => Twist.projection k Side.zero
local notation "p₁" => Twist.projection k Side.infinity
local notation "ι" => Equalizer.inclusion k
local notation "t" => zeroMap k ≫ chartMap k Side.zero

def frame : Twist.chartLine k ≅ functions (line k) :=
  GLCAffineTildeUnit.frameIso (M := ModuleCat.of k[X] k[X]) (LinearEquiv.refl k[X] k[X])

abbrev canonical := Equalizer.sheaf k (-2)
def first := Equalizer.left k (-2) ≫ (push j₀).map (frame k).hom
def second := Equalizer.right k (-2) ≫ (push j₁).map (frame k).hom

private theorem from_zero :
    Equalizer.fromZero k ≫ (push ι).map (Twist.trivial p₀).hom =
      (push j₀).map (frame k).hom ≫ edge j₀ p₀ ι rfl := by
  unfold Equalizer.fromZero
  rw [boundary_post, Category.id_comp]
  exact boundary_frame j₀ p₀ ι rfl (frame k).hom

private theorem frame_scale {X W Z : Scheme.{u}} (j : X ⟶ Z) (f : W ⟶ X) (s : W ⟶ Z)
    (e : f ≫ j = s) {M : X.Modules} {N : W.Modules} (r : M ⟶ functions X)
    (t' : (pull f).obj M ⟶ N) (v : N ⟶ functions W) (w : functions W ⟶ functions W)
    (h : t' ≫ v = ((pull f).map r ≫ (pullUnitIso f).hom) ≫ w) :
    Equalizer.boundary j f s e M N t' ≫ (push s).map v =
      (push j).map r ≫ edge j f s e ≫ (push s).map w := by
  rw [boundary_post, h, ← boundary_post, boundary_frame, Category.assoc]

private theorem from_infinity :
    Equalizer.fromInfinity k (-2) ≫ (push ι).map (Twist.trivial p₀).hom =
      (push j₁).map (frame k).hom ≫ edge j₁ p₁ ι (Twist.intersection k).w.symm ≫
        (push ι).map (Twist.scale k (-2)).hom :=
  frame_scale j₁ p₁ ι (Twist.intersection k).w.symm (frame k).hom
    ((Twist.twist k (-2)).change Side.infinity Side.zero).hom
    (Twist.trivial p₀).hom (Twist.scale k (-2)).hom (Twist.change_frame k (-2))

theorem twist_equation :
    (first k ≫ edge j₀ p₀ ι rfl) ≫ (push ι).map (scalar (Twist.power k 2)) =
      second k ≫ edge j₁ p₁ ι (Twist.intersection k).w.symm := by
  let e := (push ι).mapIso (Twist.scale k (-2))
  have h : first k ≫ edge j₀ p₀ ι rfl =
      (second k ≫ edge j₁ p₁ ι (Twist.intersection k).w.symm) ≫ e.hom := by
    have h := congrArg (fun u : canonical k ⟶ Equalizer.overlapPush k =>
      u ≫ (push ι).map (Twist.trivial p₀).hom) (Equalizer.square k (-2)).w
    dsimp only at h
    rw [Category.assoc, Category.assoc, from_zero, from_infinity] at h
    unfold first second
    simp only [Category.assoc]
    exact h
  rw [h]
  rw [Category.assoc, show (push ι).map (scalar (Twist.power k 2)) = e.inv from rfl,
    e.hom_inv_id, Category.comp_id]

private theorem inclusion_eq : (openIso k).hom ≫ ι = t := by
  unfold Equalizer.inclusion
  rw [← Category.assoc, zero_projection]

theorem overlap_equation :
    (first k ≫ edge j₀ (zeroMap k) t rfl) ≫ (push t).map (changeFrame k).hom =
      (-second k) ≫ edge j₁ (infinityMap k) t (intersection k).w.symm := by
  have h := congrArg (fun r : canonical k ⟶ (push ι).obj
    (functions (Overlap.punctured k).toScheme) =>
      r ≫ edge ι (openIso k).hom t (inclusion_eq k)) (twist_equation k)
  dsimp only at h
  rw [Category.assoc, edge_scalar, ← Category.assoc, Category.assoc (first k),
    edge_comp _ _ _ _ _ _ _ (zero_projection k) _ rfl, Category.assoc (second k),
    edge_comp _ _ _ _ _ _ _ (infinity_projection k) _ (intersection k).w.symm] at h
  rw [jacobian, push_neg, Preadditive.comp_neg, Preadditive.neg_comp, h]

end
end GLCAffineCartier.Signed
