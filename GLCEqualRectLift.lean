import GLCPairRectTest
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.EqualRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

open ConeRotation (constant constant_face)
variable (h : Z ⟶ W) (a b : X ⟶ bundle h) (p : (hom X Z) _⦋1⦌)

/-- The kernel corrections have constant projection. They correct the
two ends independently, using the deformation over the base. -/
def adjust : (families X (bundle h) (op ⦋1⦌)) :=
  let q : families X (bundle h) _ := Three.post (PathRect.back h) p
  let u : families X (bundle h) _ := Three.pre a (shrink h)
  let v : families X (bundle h) _ := Three.pre b (shrink h)
  let r : families X (bundle h) _ := constant (a ≫ proj h ≫ PathRect.back h)
  let s : families X (bundle h) _ := constant b
  q + u - r + s - v

theorem project : Three.post (proj h) (adjust h a b p) = p := by
  apply LinearPost.ext
  intro s i x
  change atMap p i x + ((proj h).app s).hom ((a.app s).hom x) -
    ((proj h).app s).hom ((a.app s).hom x) + ((proj h).app s).hom ((b.app s).hom x) -
    ((proj h).app s).hom ((b.app s).hom x) = atMap p i x
  abel

def mix (q u r s v : (hom X Y) _⦋0⦌) : (hom X Y) _⦋0⦌ := by
  change families X Y (op ⦋0⦌) at *
  exact q + u - r + s - v

theorem head_mix (x y z : (hom X Y) _⦋0⦌) : mix x y x z z = y := by
  unfold mix
  change families X Y (op ⦋0⦌) at x y z
  exact (show ∀ {A : Type u} [AddCommGroup A] (a b c : A), a + b - a + c - c = b from by intros; abel) x y z

theorem tail_mix (x y z : (hom X Y) _⦋0⦌) : mix x y y z x = z := by
  unfold mix
  change families X Y (op ⦋0⦌) at x y z
  exact (show ∀ {A : Type u} [AddCommGroup A] (a b c : A), a + b - b + c - a = c from by intros; abel) x y z

theorem ends (e : (hom X Z).δ 1 p = homEquiv' _ _ (a ≫ proj h))
    (f : (hom X Z).δ 0 p = homEquiv' _ _ (b ≫ proj h)) :
    (sHom X (bundle h)).δ 1 (adjust h a b p) = homEquiv' _ _ a ∧
    (sHom X (bundle h)).δ 0 (adjust h a b p) = homEquiv' _ _ b := by
  have m (i : Fin 2) :
      (sHom X (bundle h)).δ i (adjust h a b p) =
      mix ((sHom X (bundle h)).δ i (Three.post (PathRect.back h) p))
        ((sHom X (bundle h)).δ i (Three.pre a (shrink h)))
        ((sHom X (bundle h)).δ i (constant (a ≫ proj h ≫ PathRect.back h)))
        ((sHom X (bundle h)).δ i (constant b))
        ((sHom X (bundle h)).δ i (Three.pre b (shrink h))) := rfl
  constructor
  · erw [m,Three.post_end (PathRect.back h) p 1 _ e,Three.pre_end _ _ _ _ (deformation h).1,
      Three.pre_end _ _ _ _ (deformation h).1,constant_face,constant_face,
      comp_id,comp_id,assoc]
    exact head_mix _ _ _
  erw [m,Three.post_end (PathRect.back h) p 0 _ f,Three.pre_end _ _ _ _ (deformation h).2.1,
    Three.pre_end _ _ _ _ (deformation h).2.1,constant_face,constant_face,assoc]
  exact tail_mix _ _ _

end GLCFoundations.EqualRect
