import GLCRotationWhisker

/-! # Postcomposition of a coherent triangle in the simplicial nerve

The two degeneracies of the postcomposed edge determine a tetrahedron
whose first and second faces are strict composition triangles.
-/
open CategoryTheory Opposite Simplicial SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FiberRotation
open CoherentNerve ConeRotation
variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  {X Y Z W : C} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W)
  (s : (sHom X Z) _⦋1⦌) (hs : (sHom X Z).δ 0 s = homEquiv' _ _ (a ≫ b))

def diagram : Three.Diagram a b c s (constant (b ≫ c)) where
  hs := hs
  ht := constant_face _ 0
  a := (sHom X W).σ 1 (Three.post c s)
  b := (sHom X W).σ 0 (Three.post c s)
  ha := by
    refine (congrFun ((sHom X W).δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1))
      (by decide)) (Three.post c s)).trans ?_
    change (sHom X W).σ 0 ((sHom X W).δ 0 (Three.post c s)) = _
    rw [Three.post_end c s 0 _ hs,constant_degen,constant_pre,Category.assoc]
  hb := congrFun ((sHom X W).δ_comp_σ_self (i := (0 : Fin 2))) _
  hd := (congrFun ((sHom X W).δ_comp_σ_self (i := (1 : Fin 2))) _).trans
    (congrFun ((sHom X W).δ_comp_σ_succ (i := (0 : Fin 2))) _).symm

include hs in
theorem post_faces (d : X ⟶ Z) (hd : (sHom X Z).δ 1 s = homEquiv' X Z d)
    (l : Y ⟶ W) (hl : b ≫ c = l) (w : (sHom X W) _⦋1⦌) (hw : Three.post c s = w)
    (he : (sHom X W).δ 0 w = homEquiv' _ _ (a ≫ l)) :
    let D := diagram a b c s hs
    D.face 0 = triangle b c ∧ D.face 1 = triangle d c ∧
    D.face 2 = withPath a l w he ∧ D.face 3 = withPath a b s hs := by
  subst l w
  let D := diagram a b c s hs
  refine ⟨D.face0.trans (strict_triangle _ _),
    (D.face1 _ hd _ (constant_face _ 0) ?_).trans (strict_triangle _ _),
    D.face2 _ (constant_face _ 1) _ he ?_,D.face3⟩
  · refine (congrFun ((sHom X W).δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1))
      (by decide)) (Three.post c s)).trans ?_
    change (sHom X W).σ 0 ((sHom X W).δ 1 (Three.post c s)) = _
    rw [Three.post_end c s 1 _ hd,constant_degen]
  exact congrFun ((sHom X W).δ_comp_σ_succ (i := (1 : Fin 2))) _

end GLCFoundations.FiberRotation
