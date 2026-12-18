import GLCProjectiveCubicSpace

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cubic
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart NilGauge Weight Cartier.Direct
open LaurentPolynomial (T invert)
variable {R : Type u} [CommRing R]

/-! An invertible coefficient on each chart and a common overlap scale
give an isomorphism of the actual matching sheaves. -/

variable {s t : Weights R} {a : Side.{u} → R[X]ˣ} {b : (LaurentPolynomial R)ˣ}
def Aligned (s t : Weights R) (a : Side.{u} → R[X]ˣ) (b : (LaurentPolynomial R)ˣ) :=
  ∀ i, (t i).val * res R i (a i).val = b.val * (s i).val

theorem backwards (h : Aligned s t a b) : Aligned t s (fun i => (a i)⁻¹) b⁻¹ := by
  intro i
  rw [← b.isUnit.mul_right_inj, ← mul_assoc b.val (b⁻¹).val, Units.mul_inv, one_mul,
    ← mul_assoc, ← h, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]

def component (a : Side.{u} → R[X]ˣ) (i : Side.{u}) : arm R i ⟶ arm R i :=
  (push (chart R i)).map (Effective.scale (a i).val)

def center (b : (LaurentPolynomial R)ˣ) : tip R ⟶ tip R :=
  (push (common R)).map (Effective.scale b.val)

theorem align (h : Aligned s t a b) :
    Effective.CompatibleMap (boundary s) (boundary t) (component a) (center b) :=
  Effective.aligned_push (chart R) (fun i => Spec.map (CommRingCat.ofHom (res R i)))
    (common R) (route R)
    (fun i => Effective.edge (res R i) (s i)) (fun i => Effective.edge (res R i) (t i))
    (fun i => Effective.scale (a i).val) (Effective.scale b.val)
    (fun i => Effective.scale_square (res R i) (s i) (t i) (a i).val b.val (h i))

def proj (t : Weights R) (i : Side.{u}) : glued t ⟶ arm R i := Effective.pr (boundary t) i

theorem cancel_chart (h : Aligned s t a b) (i : Side.{u}) :
    (Effective.liftMap (align h) ≫ Effective.liftMap (align (backwards h))) ≫ proj s i =
      𝟙 (glued s) ≫ proj s i := by
  unfold proj
  rw [Category.assoc, Effective.lift_pr, ← Category.assoc, Effective.lift_pr,
    Category.assoc, Category.id_comp]
  unfold component
  rw [← Functor.map_comp, ← Effective.scale_mul, Units.inv_mul,
    Effective.scale_one, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

def iso (h : Aligned s t a b) : glued s ≅ glued t where
  hom := Effective.liftMap (align h)
  inv := Effective.liftMap (align (backwards h))
  hom_inv_id := (Effective.pb _).hom_ext (cancel_chart h _) (cancel_chart h _)
  inv_hom_id := by
    have l := cancel_chart (backwards h)
    simp only [inv_inv] at l
    exact (Effective.pb _).hom_ext (l _) (l _)

theorem iso_chart (h : Aligned s t a b) (i : Side.{u}) :
    (iso h).hom ≫ proj t i = proj s i ≫ component a i :=
  Effective.lift_pr (align h) i

end
end GLC1.ProjectiveLine.Cubic
