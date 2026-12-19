import GLCEqualRectHorns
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

local notation "N" => LinearPost.nerve k
open DoubleRect (turn cap fill32)

abbrev triple (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) : N _⦋3⦌ :=
  strict (ComposableArrows.mk₃ f g h)

theorem triple_faces (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    (N).δ 0 (triple f g h) = triangle g h ∧
    (N).δ 1 (triple f g h) = triangle (f ≫ g) h ∧
    (N).δ 3 (triple f g h) = triangle f g := by
  have m (i : Fin 4) : (N).δ i (triple f g h) =
      strict ((CategoryTheory.nerve (Obj k)).δ i (ComposableArrows.mk₃ f g h)) :=
    (congrFun ((comparison (Obj k)).naturality (SimplexCategory.δ i).op) _).symm
  refine ⟨(DoubleRect.strict_faces f g h).1,?_,?_⟩
  all_goals
    rw [m]
    apply congrArg strict
    exact ComposableArrows.ext₂ rfl rfl rfl
      (by simp only [eqToHom_refl,id_comp,comp_id]; rfl)
      (by simp only [eqToHom_refl,id_comp,comp_id]; rfl)

theorem link {A B C : Obj k} (g : Y ⟶ Z) (h : Z ⟶ W)
    (a : A ⟶ B) (b : B ⟶ C)
    (e : (N).δ 0 (triangle a b) = (N).δ 0 (triangle g h)) :
    ∃ r : A ⟶ Z, triangle a b = triangle r h := by
  rw [(triangle_faces _ _).2.1,(triangle_faces _ _).2.1] at e
  have s : B = Z := congrArg (fun x => x.obj (edgePoint 0)) e
  have t : C = W := congrArg (fun x => x.obj (edgePoint 1)) e
  subst B C
  obtain rfl := edge_injective e
  exact ⟨a,rfl⟩

theorem align_lift {A B C : Obj k} (g : Y ⟶ Z) (a : X ⟶ Z)
    (h : B ⟶ C) (j : A ⟶ bundle h)
    (e : edge h = edge g) (v : edge (j ≫ start h) = edge a) :
    ∃ r : X ⟶ bundle g, r ≫ start g = a ∧ triangle r (start g) = triangle j (start h) := by
  have s : B = Y := congrArg (fun x => x.obj (edgePoint 0)) e
  have t : C = Z := congrArg (fun x => x.obj (edgePoint 1)) e
  have u : A = X := congrArg (fun x => x.obj (edgePoint 0)) v
  subst B C A
  obtain rfl := edge_injective e
  exact ⟨j,edge_injective v,rfl⟩

theorem common_panel (g : Y ⟶ Z) (h : Z ⟶ W) :
    ∃ E : N _⦋3⦌, (N).δ 0 E = triangle g h ∧
      (N).δ 1 E = triangle (start g) h ∧ (N).δ 3 E = PairRect.corner (edge g) := by
  letI := LinearPost.quasicategory k
  have c : PairRect.corner (edge g) = withPath (proj g) g (walk g) (walk_end g) := by
    exact congrArg (fun l : Y ⟶ Z => withPath (proj l) l (walk l) (walk_end l)) (arrow_edge g)
  rw [c]
  have w := withPath_faces (proj g) g (walk g) (walk_end g) (start g) (walk_start g)
  exact fill32 _ _ _ ((triangle_faces _ _).2.1.trans (triangle_faces _ _).2.1.symm)
    (w.2.1.trans (triangle_faces _ _).1.symm) (w.2.2.trans (triangle_faces _ _).1.symm)

end GLCFoundations.EqualRect
