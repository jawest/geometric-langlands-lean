import GLCTetrahedron

/-! # Precomposing a coherent triangle in the actual nerve

The two degeneracies of the whiskered path give the long mapping
square. The two faces incident with the new edge are strict triangles.
-/
open CategoryTheory Opposite Simplicial SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.ConeRotation
open CoherentNerve
variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  {X Y Z W : C} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W)

def constant (u : X ⟶ Y) : (sHom X Y) _⦋1⦌ :=
  (eHomEquiv SSet u).app (op ⦋1⦌) PUnit.unit

theorem constant_face (i : Fin 2) : (sHom X Y).δ i (constant a) = homEquiv' X Y a :=
  (congrFun ((eHomEquiv SSet a).naturality (SimplexCategory.δ i).op) PUnit.unit).symm

theorem constant_degen : (sHom X Y).σ 0 (homEquiv' X Y a) = constant a :=
  (congrFun ((eHomEquiv SSet a).naturality (SimplexCategory.σ (0 : Fin 1)).op) PUnit.unit).symm

theorem constant_post : Three.post b (constant a) = constant (a ≫ b) := by
  rw [Three.post,constant,constant,eHomEquiv_comp]
  rfl

theorem constant_pre : Three.pre a (constant b) = constant (a ≫ b) := by
  rw [Three.pre,constant,constant,eHomEquiv_comp]
  rfl

theorem strict_triangle :
    withPath a b (constant (a ≫ b)) (constant_face _ 0) = triangle a b := by
  have h : short01 (triangle a b) = a := (eHomEquiv SSet).symm_apply_apply a
  have e : short12 (triangle a b) = b := (eHomEquiv SSet).symm_apply_apply b
  have aux {a' : X ⟶ Y} {b' : Y ⟶ Z}
      (u : (sHom X Z) _⦋1⦌) (hu : (sHom X Z).δ 0 u = homEquiv' X Z (a' ≫ b'))
      (ha : a' = a) (hb : b' = b) (he : u = constant (a ≫ b)) :
      withPath a b (constant (a ≫ b)) (constant_face _ 0) = withPath a' b' u hu := by
    subst a' b' u
    rfl
  exact (aux _ (trianglePath_tgt (triangle a b)) h e rfl).trans (reconstruct _)

variable (t : (sHom Y W) _⦋1⦌)
  (ht : (sHom Y W).δ 0 t = homEquiv' _ _ (b ≫ c))

def diagram : Three.Diagram a b c (constant (a ≫ b)) t where
  hs := constant_face _ 0
  ht := ht
  a := (sHom X W).σ 0 (Three.pre a t)
  b := (sHom X W).σ 1 (Three.pre a t)
  ha := congrFun ((sHom X W).δ_comp_σ_self (i := (0 : Fin 2))) _
  hb := by
    refine (congrFun ((sHom X W).δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1))
      (by decide)) (Three.pre a t)).trans ?_
    change (sHom X W).σ 0 ((sHom X W).δ 0 (Three.pre a t)) = _
    rw [Three.pre_end a t 0 _ ht,constant_degen,constant_post,Category.assoc]
  hd := (congrFun ((sHom X W).δ_comp_σ_succ (i := (0 : Fin 2))) _).trans
    (congrFun ((sHom X W).δ_comp_σ_self (i := (1 : Fin 2))) _).symm

include ht in
theorem whisker_faces (d : Y ⟶ W) (hd : (sHom Y W).δ 1 t = homEquiv' Y W d)
    (l : X ⟶ Z) (hl : a ≫ b = l) (w : (sHom X W) _⦋1⦌) (hw : Three.pre a t = w)
    (he : (sHom X W).δ 0 w = homEquiv' _ _ (l ≫ c)) :
    let D := diagram a b c t ht
    D.face 0 = withPath b c t ht ∧ D.face 1 = withPath l c w he ∧
    D.face 2 = triangle a d ∧ D.face 3 = triangle a b := by
  subst l w
  let D := diagram a b c t ht
  refine ⟨D.face0,D.face1 _ (constant_face _ 1) _ he ?_,
    (D.face2 _ hd _ (constant_face _ 0) ?_).trans (strict_triangle _ _),
    D.face3.trans (strict_triangle _ _)⟩
  · exact congrFun ((sHom X W).δ_comp_σ_succ (i := (1 : Fin 2))) _
  refine (congrFun ((sHom X W).δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1))
    (by decide)) (Three.pre a t)).trans ?_
  change (sHom X W).σ 0 ((sHom X W).δ 1 (Three.pre a t)) = _
  rw [Three.pre_end a t 1 _ hd,constant_degen]

end GLCFoundations.ConeRotation
