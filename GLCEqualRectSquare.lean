import GLCEqualRectLift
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

open ConeRotation (constant constant_face strict_triangle constant_degen)
variable (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (s : (hom X Z) _⦋1⦌) (hs : (hom X Z).δ 0 s = homEquiv' _ _ (f ≫ g))

def postSquare (hs : (hom X Z).δ 0 s = homEquiv' _ _ (f ≫ g)) : Three.Diagram f g h s (constant (g ≫ h)) where
  hs := hs
  ht := constant_face _ 0
  a := (hom X W).σ 1 (Three.post h s)
  b := (hom X W).σ 0 (Three.post h s)
  ha := by
    refine (congrFun ((hom X W).δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1))
      (by decide)) (Three.post h s)).trans ?_
    change (sHom X W).σ 0 ((sHom X W).δ 0 (Three.post h s)) = _
    rw [Three.post_end h s 0 _ hs,constant_degen,ConeRotation.constant_pre,assoc]
  hb := congrFun ((hom X W).δ_comp_σ_self (i := (0 : Fin 2))) _
  hd := (congrFun ((hom X W).δ_comp_σ_self (i := (1 : Fin 2))) _).trans
    (congrFun ((hom X W).δ_comp_σ_succ (i := (0 : Fin 2))) _).symm

include hs in
theorem post_faces (a : X ⟶ Z) (ha : (hom X Z).δ 1 s = homEquiv' _ _ a)
    (p : (hom X W) _⦋1⦌) (hp : (hom X W).δ 0 p = homEquiv' _ _ (f ≫ g ≫ h))
    (e : Three.post h s = p) :
    let D := postSquare f g h s hs
    D.face 0 = triangle g h ∧ D.face 1 = triangle a h ∧ D.face 2 = withPath f (g ≫ h) p hp ∧
      D.face 3 = withPath f g s hs := by
  let D := postSquare f g h s hs
  refine ⟨D.face0.trans (strict_triangle _ _),
    (D.face1 _ ha _ (constant_face _ 0) ?_).trans (strict_triangle _ _),
    D.face2 _ (constant_face _ 1) _ hp ?_, D.face3⟩
  · refine (congrFun ((sHom X W).δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1))
      (by decide)) (Three.post h s)).trans ?_
    change (sHom X W).σ 0 ((sHom X W).δ 1 (Three.post h s)) = _
    rw [Three.post_end h s 1 _ ha,constant_degen]
  exact (congrFun ((hom X W).δ_comp_σ_succ (i := (1 : Fin 2))) _).trans e

end GLCFoundations.EqualRect
