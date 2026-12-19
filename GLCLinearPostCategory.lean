import GLCLinearPostParameters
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

/-- Composition uses both inputs at the same parameter. -/
def compose (F : (hom X Y).obj t) (G : (hom Y Z).obj t) : (hom X Z).obj t :=
  ⟨fun s f => (atMap G f).comp (atMap F f),by
    intro i j f g x
    exact (natural G f g (atMap F f x)).trans (congrArg (atMap G (f ≫ g)) (natural F f g x))⟩

def composition (X Y Z : Obj k) : hom X Y ⊗ hom Y Z ⟶ hom X Z where
  app _ z := compose z.1 z.2
  naturality _ _ _ := rfl

def name (f : X ⟶ Y) : 𝟙_ SSet ⟶ hom X Y where
  app _ _ := ⟨fun i _ => (f.app i).hom,by
    intro i j h g x
    exact (congrArg (fun p => ModuleCat.Hom.hom p x) (f.naturality g)).symm⟩
  naturality _ _ _ := rfl

theorem value_name (F : 𝟙_ SSet ⟶ hom X Y) (f : t ⟶ s) :
    atMap (F.app t PUnit.unit) f = atMap (F.app s PUnit.unit) (𝟙 s) := by
  have e : (hom X Y).map f (F.app t PUnit.unit) = F.app s PUnit.unit :=
    (congrFun (F.naturality f) PUnit.unit).symm
  rw [← e,reindex,comp_id]

def decode (F : 𝟙_ SSet ⟶ hom X Y) : X ⟶ Y where
  app t := ModuleCat.ofHom (atMap (F.app t PUnit.unit) (𝟙 t))
  naturality t s f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have e := natural (F.app t PUnit.unit) (𝟙 t) f x
    rw [id_comp,value_name F f] at e
    exact e.symm

def nameEquiv (X Y : Obj k) : (X ⟶ Y) ≃ (𝟙_ SSet ⟶ hom X Y) where
  toFun := name
  invFun := decode
  left_inv _ := rfl
  right_inv F := by
    apply NatTrans.ext
    funext t z
    apply LinearPost.ext
    intro s f x
    exact congrArg (fun h : X.obj s →ₗ[k] Y.obj s => h x) (value_name F f).symm

/-- The ordinary category here has actual simplicial linear maps. -/
scoped instance enrichment : SimplicialCategory (Obj k) where
  Hom := hom
  id X := name (𝟙 X)
  comp := composition
  id_comp X Y := by apply NatTrans.ext; funext t x; rfl
  comp_id X Y := by apply NatTrans.ext; funext t x; rfl
  assoc W X Y Z := by apply NatTrans.ext; funext t x; rfl
  homEquiv := nameEquiv _ _
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := rfl

abbrev nerve (k : Type u) [Field k] := SimplicialNerve (Obj k)

theorem quasicategory (k : Type u) [Field k] : SSet.Quasicategory (nerve k) :=
  simplicialNerve_quasicategory (C:=Obj k) kan

end GLCFoundations.LinearPost
