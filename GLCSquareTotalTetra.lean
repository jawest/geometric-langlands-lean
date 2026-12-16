import GLCFiberRotationPost

/-! # Retain a specified diagonal track in the two comparison tetrahedra -/
open CategoryTheory Opposite Simplicial SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.SquareTotal
open CoherentNerve ConeRotation
variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  {X Y Z W : C} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W)
local notation "N" => SimplicialNerve C

theorem post_tetra (s : (sHom X Z) _⦋1⦌)
    (hs : (sHom X Z).δ 0 s = homEquiv' _ _ (a ≫ b))
    (d : X ⟶ Z) (hd : (sHom X Z).δ 1 s = homEquiv' _ _ d)
    (l : Y ⟶ W) (hl : b ≫ c = l)
    (w : (sHom X W) _⦋1⦌) (hw : (sHom X W).δ 0 w = homEquiv' _ _ (a ≫ l))
    (r : (sHom X W) _⦋1⦌) (hr : (sHom X W).δ 0 r = homEquiv' _ _ (d ≫ c))
    (m : (sHom X W) _⦋2⦌) (h₀ : (sHom X W).δ 0 m = Three.post c s)
    (h₁ : (sHom X W).δ 1 m = w) (h₂ : (sHom X W).δ 2 m = r) :
    ∃ z : N _⦋3⦌, (N).δ 3 z = withPath a b s hs ∧ (N).δ 2 z = withPath a l w hw ∧
      (N).δ 1 z = withPath d c r hr ∧ (N).δ 0 z = triangle b c := by
  subst l
  let D : Three.Diagram a b c s (constant (b ≫ c)) :=
    { FiberRotation.diagram a b c s hs with
      a := (sHom X W).σ 1 w
      b := m
      ha := by
        refine (congrFun ((sHom X W).δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1))
          (by decide)) w).trans ?_
        change (sHom X W).σ 0 ((sHom X W).δ 0 w) = _
        rw [hw,constant_degen,constant_pre]
      hb := h₀
      hd := (congrFun ((sHom X W).δ_comp_σ_self (i := (1 : Fin 2))) w).trans h₁.symm }
  exact ⟨D.tetrahedron,D.face3,D.face2 _ (constant_face _ 1) _ hw
    (congrFun ((sHom X W).δ_comp_σ_succ (i := (1 : Fin 2))) _),
    D.face1 _ hd _ hr h₂,D.face0.trans (strict_triangle _ _)⟩

theorem pre_tetra (t : (sHom Y W) _⦋1⦌)
    (ht : (sHom Y W).δ 0 t = homEquiv' _ _ (b ≫ c))
    (d : Y ⟶ W) (hd : (sHom Y W).δ 1 t = homEquiv' _ _ d)
    (l : X ⟶ Z) (hl : a ≫ b = l)
    (w : (sHom X W) _⦋1⦌) (hw : (sHom X W).δ 0 w = homEquiv' _ _ (l ≫ c))
    (r : (sHom X W) _⦋1⦌) (hr : (sHom X W).δ 0 r = homEquiv' _ _ (a ≫ d))
    (m : (sHom X W) _⦋2⦌) (h₀ : (sHom X W).δ 0 m = Three.pre a t)
    (h₁ : (sHom X W).δ 1 m = w) (h₂ : (sHom X W).δ 2 m = r) :
    ∃ z : N _⦋3⦌, (N).δ 0 z = withPath b c t ht ∧ (N).δ 1 z = withPath l c w hw ∧
      (N).δ 2 z = withPath a d r hr ∧ (N).δ 3 z = triangle a b := by
  subst l
  let D : Three.Diagram a b c (constant (a ≫ b)) t :=
    { ConeRotation.diagram a b c t ht with
      a := m
      b := (sHom X W).σ 1 w
      ha := h₀
      hb := by
        refine (congrFun ((sHom X W).δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1))
          (by decide)) w).trans ?_
        change (sHom X W).σ 0 ((sHom X W).δ 0 w) = _
        rw [hw,constant_degen,constant_post]
      hd := h₁.trans (congrFun ((sHom X W).δ_comp_σ_self (i := (1 : Fin 2))) w).symm }
  exact ⟨D.tetrahedron,D.face0,D.face1 _ (constant_face _ 1) _ hw
    (congrFun ((sHom X W).δ_comp_σ_succ (i := (1 : Fin 2))) _),
    D.face2 _ hd _ hr h₂,D.face3.trans (strict_triangle _ _)⟩

end GLCFoundations.SquareTotal
