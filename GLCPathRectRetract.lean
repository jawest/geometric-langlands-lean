import GLCPathRectWalk
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PathRect
open scoped Classical LinearPost
open CoherentNerve LinearPost
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}

def later (i j : Time s) : Time s :=
  (show s.unop ⟶ ⦋1⦌ from SimplexCategory.Hom.mk
    ⟨fun l => max (i.unop.toOrderHom l) (j.unop.toOrderHom l),
      fun _ _ h => max_le_max (i.unop.toOrderHom.monotone h)
        (j.unop.toOrderHom.monotone h)⟩).op

theorem later_last (i : Time s) : later i (stop s 1) = stop s 1 := by
  apply Quiver.Hom.unop_inj
  ext l : 3
  exact max_eq_right (show i.unop.toOrderHom l ≤ (1 : Fin 2) from Fin.le_last _)

theorem later_face (i : op ⦋0⦌ ⟶ t) (f : t ⟶ s) (j : Time s) :
    later ((SimplexCategory.δ (1 : Fin 2)).op ≫ i ≫ f) j = j ∧
    later ((SimplexCategory.δ (0 : Fin 2)).op ≫ i ≫ f) j = stop s 1 := by
  constructor
  · apply Quiver.Hom.unop_inj
    ext l : 3
    change max ((SimplexCategory.δ (1 : Fin 2)).toOrderHom
      (i.unop.toOrderHom (f.unop.toOrderHom l))) (j.unop.toOrderHom l) = _
    rw [@Subsingleton.elim (Fin 1) _ (i.unop.toOrderHom (f.unop.toOrderHom l)) 0]
    exact max_eq_right (show (0 : Fin 2) ≤ j.unop.toOrderHom l from Fin.zero_le _)
  · apply Quiver.Hom.unop_inj
    ext l : 3
    change max ((SimplexCategory.δ (0 : Fin 2)).toOrderHom
      (i.unop.toOrderHom (f.unop.toOrderHom l))) (j.unop.toOrderHom l) = _
    rw [@Subsingleton.elim (Fin 1) _ (i.unop.toOrderHom (f.unop.toOrderHom l)) 0]
    exact max_eq_left (Fin.le_last _)

/-- A simplicially linear contraction along the fibers of the projection. -/
def shrink (g : Y ⟶ Z) : (hom (bundle g) (bundle g)) _⦋1⦌ :=
  ⟨fun _ i =>
    { toFun := fun a => ⟨(base a, fun _ f j => part a f (later (i ≫ f) j)), by
        constructor
        · intro s r f l j
          exact a.property.1 f l (later (i ≫ f) j)
        · intro s f
          exact (congrArg (part a f) (later_last (i ≫ f))).trans (a.property.2 f)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }, by intro s r i f a; rfl⟩

theorem deformation (g : Y ⟶ Z) :
    (hom _ _).δ 1 (shrink g) = homEquiv' _ _ (𝟙 (bundle g)) ∧
    (hom _ _).δ 0 (shrink g) = homEquiv' _ _ (proj g ≫ back g) ∧
    pre (back g) (shrink g) = (name (back g)).app _ PUnit.unit ∧
    LinearPost.compose (shrink g) ((name (proj g)).app _ PUnit.unit) =
      (name (proj g)).app _ PUnit.unit := by
  refine ⟨?_,?_,rfl,rfl⟩
  · apply LinearPost.ext
    intro t i a
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext s f j
    exact congrArg (part a f) (later_face i f j).1
  · apply LinearPost.ext
    intro t i a
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext s f j
    exact (congrArg (part a f) (later_face i f j).2).trans (a.property.2 f)

end GLCFoundations.PathRect
