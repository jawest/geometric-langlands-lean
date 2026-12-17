import GLCOutgoingTest

/-! # The Bousfield–Kan end in simplicial sets

For a covariant diagram D the weight at i is the nerve of J/i.
An n-simplex is an actual natural transformation W × Δ[n] ⟶ D.
-/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Opposite Simplicial MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.BK
open scoped Classical
open SimplicialModule Outgoing MappingFiber PathExtension
variable {J : Type u} [Category.{u} J] {D E : J ⥤ SSet.{u}}
variable {m n : SimplexCategoryᵒᵖ}

abbrev weight (J : Type u) [Category.{u} J] : J ⥤ SSet.{u} :=
  Over.mapFunctor J ⋙ CategoryTheory.nerveFunctor

abbrev param (n : SimplexCategoryᵒᵖ) : SSet.{u} := SSet.stdSimplex.obj n.unop
abbrev domain (J : Type u) [Category.{u} J] (n : SimplexCategoryᵒᵖ) :=
  weight J ⋙ tensorRight (param n)

def resize (J : Type u) [Category.{u} J] (θ : n ⟶ m) :
    domain J m ⟶ domain J n where
  app i := (weight J).obj i ◁ SSet.stdSimplex.map θ.unop
  naturality _ _ _ := rfl

def holim (D : J ⥤ SSet.{u}) : SSet.{u} where
  obj n := domain J n ⟶ D
  map θ x := resize J θ ≫ x
  map_id n := by
    funext x
    apply NatTrans.ext
    funext i
    apply NatTrans.ext
    funext t p
    change (x.app i).app t (p.1,ULift.up (p.2.down ≫ 𝟙 _)) = (x.app i).app t p
    rw [comp_id]
    rfl
  map_comp θ φ := by
    funext x
    apply NatTrans.ext
    funext i
    apply NatTrans.ext
    funext t p
    rfl

def change (f : D ⟶ E) : holim D ⟶ holim E where
  app _ x := x ≫ f
  naturality _ _ θ := by funext x; exact assoc (resize J θ) x f

def snd (A B : SSet.{u}) : A ⊗ B ⟶ B where
  app _ p := p.2
  naturality _ _ _ := rfl

def constant (c : Cone D) (x : c.pt.obj n) : domain J n ⟶ D where
  app i := snd _ _ ≫ SSet.yonedaEquiv.symm x ≫ c.π.app i
  naturality := by
    intro i j f
    rw [assoc,assoc,c.w]
    rfl

/-- The canonical augmentation sends each strict cone to a family
constant in the overcategory direction. -/
def augment (c : Cone D) : c.pt ⟶ holim D where
  app _ x := constant c x
  naturality := by
    intro n m θ
    funext x
    apply NatTrans.ext
    funext i
    apply NatTrans.ext
    funext t p
    exact congrArg ((c.π.app i).app t)
      (FunctorToTypes.map_comp_apply c.pt θ p.2.down.op x).symm

theorem augment_natural (c : Cone D) (d : Cone E) (f : D ⟶ E) (u : c.pt ⟶ d.pt)
    (h : ∀ i, c.π.app i ≫ f.app i = u ≫ d.π.app i) :
    augment c ≫ change f = u ≫ augment d := by
  apply NatTrans.ext
  funext n x
  apply NatTrans.ext
  funext i
  change (_ ≫ _ ≫ c.π.app i) ≫ f.app i = _ ≫ _ ≫ d.π.app i
  rw [assoc,assoc,h,← assoc _ u]
  apply NatTrans.ext
  funext t p
  exact congrArg ((d.π.app i).app t) (FunctorToTypes.naturality _ _ u p.2.down.op x)

end GLCFoundations.FieldStages.BK
