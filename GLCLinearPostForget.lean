import GLCLinearPostCategory
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.LinearPost
open scoped Classical Spaces TensorProduct
open SimplicialModule (underlying)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}

variable {X Y Z W : Obj k}

/-- The input and parameter are evaluated in one simplicial degree. -/
def evaluate (X Y : Obj k) : underlying X ⊗ hom X Y ⟶ underlying Y where
  app t z := atMap z.2 (𝟙 t) z.1
  naturality t s f := by
    funext z
    change atMap ((hom X Y).map f z.2) (𝟙 s) ((X.map f).hom z.1) =
      (Y.map f).hom (atMap z.2 (𝟙 t) z.1)
    rw [natural,reindex,comp_id,id_comp]

def realize (X Y : Obj k) : hom X Y ⟶ Spaces.maps (underlying X) (underlying Y) :=
  MonoidalClosed.curry (evaluate X Y)

theorem apply_realize (F : (hom X Y).obj t) (x : X.obj t) :
    (Spaces.eval _ _).app t (x,(realize X Y).app t F) = atMap F (𝟙 t) x := by
  have e := MonoidalClosed.uncurry_curry (evaluate X Y)
  rw [MonoidalClosed.uncurry_eq] at e
  exact congrFun (NatTrans.congr_app e t) (x,F)

theorem realize_injective (X Y : Obj k) (t) : Function.Injective ((realize X Y).app t) := by
  intro F G h
  apply LinearPost.ext
  intro s f x
  have e : (realize X Y).app s ((hom X Y).map f F) =
      (realize X Y).app s ((hom X Y).map f G) :=
    (congrFun ((realize X Y).naturality f) F).trans
      ((congrArg ((Spaces.maps _ _).map f) h).trans (congrFun ((realize X Y).naturality f) G).symm)
  have q := congrArg (fun z => (Spaces.eval (underlying X) (underlying Y)).app s (x,z)) e
  dsimp only at q
  rw [apply_realize,apply_realize,reindex,reindex,comp_id] at q
  exact q

theorem realize_id (X : Obj k) :
    name (𝟙 X) ≫ realize X X = MonoidalClosed.id (underlying X) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left,realize,MonoidalClosed.uncurry_curry,
    MonoidalClosed.id_eq,MonoidalClosed.uncurry_curry]
  apply NatTrans.ext
  funext t z
  rfl

theorem realize_comp (X Y Z : Obj k) :
    composition X Y Z ≫ realize X Z =
      (realize X Y ⊗ realize Y Z) ≫ MonoidalClosed.comp _ _ _ := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left,MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_eq,MonoidalClosed.uncurry_eq]
  apply NatTrans.ext
  funext t z
  let x := z.1
  let F := z.2.1
  let G := z.2.2
  change (Spaces.eval _ _).app t (x,(realize X Z).app t (compose F G)) =
    (Spaces.eval _ _).app t (x,(MonoidalClosed.comp (underlying X) (underlying Y)
      (underlying Z)).app t ((realize X Y).app t F,(realize Y Z).app t G))
  rw [apply_realize,Spaces.eval_comp,apply_realize,apply_realize]
  rfl

def forgetLinear (k : Type u) [Field k] : EnrichedFunctor SSet (Obj k) Spaces.Kan.{u} where
  obj X := ⟨underlying X,SimplicialModule.kan X⟩
  map := realize
  map_id := realize_id
  map_comp := realize_comp

def toKan (k : Type u) [Field k] : nerve k ⟶ Spaces.nerve.{u} :=
  Spaces.onNerve (forgetLinear k)

end GLCFoundations.LinearPost
