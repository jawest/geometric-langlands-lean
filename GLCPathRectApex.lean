import GLCPathRectLift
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

variable (g : Y ⟶ Z) (a : Z ⟶ W)

def changeTip : bundle g ⟶ bundle (g ≫ a) where
  app t := ModuleCat.ofHom
    { toFun := fun x => ⟨(base x,fun s f i => (a.app s).hom (part x f i)), by
        constructor
        · intro s r f l i
          exact (component a l _).trans (congrArg (a.app r).hom (x.property.1 f l i))
        · intro s f
          exact congrArg (a.app s).hom (x.property.2 f)⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        refine Prod.ext rfl ?_
        funext s f i
        exact map_add (a.app s).hom (part x f i) (part y f i)
      map_smul' := by
        intro c x
        apply Subtype.ext
        refine Prod.ext rfl ?_
        funext s f i
        exact map_smul (a.app s).hom c (part x f i) }
  naturality _ _ _ := rfl

def post (p : (hom X Z) _⦋1⦌) (a : Z ⟶ W) : (hom X W) _⦋1⦌ :=
  LinearPost.compose p ((name a).app _ PUnit.unit)

theorem changeTip_id : changeTip g (𝟙 Z) = 𝟙 (bundle g) := rfl

theorem changeTip_comp {V : Obj k} (b : W ⟶ V) :
    changeTip g a ≫ changeTip (g ≫ a) b = changeTip g (a ≫ b) := rfl

theorem changeTip_natural :
    changeTip g a ≫ proj (g ≫ a) = proj g ∧
    back g ≫ changeTip g a = back (g ≫ a) ∧
    changeTip g a ≫ start (g ≫ a) = start g ≫ a ∧
    pre (changeTip g a) (walk (g ≫ a)) = post (walk g) a :=
  ⟨rfl,rfl,rfl,rfl⟩

variable (f : X ⟶ Y) (p : (hom X Z) _⦋1⦌)
    (e : (hom X Z).δ 0 p = homEquiv' _ _ (f ≫ g))

include e in
theorem post_end :
    (hom X W).δ 0 (post p a) = homEquiv' _ _ (f ≫ (g ≫ a)) := by
  change LinearPost.compose ((hom X Z).δ 0 p) ((name a).app _ PUnit.unit) = _
  rw [e]; rfl

theorem raise_changeTip :
    raisePath f g p e ≫ changeTip g a = raisePath f (g ≫ a) (post p a)
      (post_end g a f p e) := rfl

end GLCFoundations.PathRect
