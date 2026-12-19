import GLCSpacesSequence
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.LinearPost
open scoped Classical Spaces TensorProduct
open SimplicialModule (underlying)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}

abbrev Obj (k : Type u) [Field k] := SimplicialObject (ModuleCat.{u} k)

/-- A simplex at t is a family of linear maps for *all* restrictions
of t. Both the simplicial argument and the parameter are reindexed. -/
def families (X Y : Obj k) (t : SimplexCategoryᵒᵖ) :
    Submodule k (∀ s : SimplexCategoryᵒᵖ, (t ⟶ s) → (X.obj s →ₗ[k] Y.obj s)) where
  carrier F := ∀ {s r : SimplexCategoryᵒᵖ} (f : t ⟶ s) (g : s ⟶ r) (x : X.obj s),
    (Y.map g).hom (F s f x) = F r (f ≫ g) ((X.map g).hom x)
  zero_mem' := by intro s r f g x; exact map_zero (Y.map g).hom
  add_mem' := by
    intro F G h l s r f g x
    exact (map_add (Y.map g).hom (F s f x) (G s f x)).trans (congrArg₂ (· + ·) (h f g x) (l f g x))
  smul_mem' := by
    intro a F h s r f g x
    exact (map_smul (Y.map g).hom a (F s f x)).trans (congrArg (a • ·) (h f g x))

variable {X Y Z W : Obj k}

def pull (f : t ⟶ s) : families X Y t →ₗ[k] families X Y s where
  toFun F := ⟨fun r g => F.val r (f ≫ g),by
    intro i j g h x
    exact (F.property (f ≫ g) h x).trans (by rw [assoc])⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def internal (X Y : Obj k) : Obj k where
  obj t := ModuleCat.of k (families X Y t)
  map f := ModuleCat.ofHom (pull f)
  map_id t := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro F
    apply Subtype.ext
    funext s g
    exact congrArg (F.val s) (id_comp g)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro F
    apply Subtype.ext
    funext s h
    exact congrArg (F.val s) (assoc f g h)

abbrev hom (X Y : Obj k) := underlying (internal X Y)

abbrev atMap (F : (hom X Y).obj t) (f : t ⟶ s) : X.obj s →ₗ[k] Y.obj s :=
  F.val s f

theorem reindex (F : (hom X Y).obj t) (f : t ⟶ s) (g : s ⟶ r) :
    atMap ((hom X Y).map f F) g = atMap F (f ≫ g) := rfl

theorem natural (F : (hom X Y).obj t) (f : t ⟶ s) (g : s ⟶ r) (x : X.obj s) :
    (Y.map g).hom (atMap F f x) = atMap F (f ≫ g) ((X.map g).hom x) :=
  F.property f g x

theorem ext {F G : (hom X Y).obj t}
    (h : ∀ (s) (f : t ⟶ s) (x : X.obj s), atMap F f x = atMap G f x) : F = G :=
  Subtype.ext (funext fun s => funext fun f => LinearMap.ext (h s f))

theorem kan (X Y : Obj k) : SSet.KanComplex (hom X Y) :=
  SimplicialModule.kan (internal X Y)

end GLCFoundations.LinearPost
