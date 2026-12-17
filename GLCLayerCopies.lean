import GLCLimitTest
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
open scoped Classical
variable {J : Type u} {S X Y K : SSet.{u+1}} {A : K.Subcomplex}
  {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

/-- A coproduct of objects in the larger simplicial universe indexed
by labels in the smaller one. The label is fixed by every operator. -/
def copies (J : Type u) (X : SSet.{u+1}) : SSet.{u+1} where
  obj t := J × X.obj t
  map φ z := (z.1,X.map φ z.2)
  map_id _ := by funext x;exact Prod.ext rfl (FunctorToTypes.map_id_apply _ _)
  map_comp φ ψ := by funext x;exact Prod.ext rfl (FunctorToTypes.map_comp_apply _ _ _ _)

def tag (X : SSet.{u+1}) (j : J) : X ⟶ copies J X where
  app _ x := (j,x)
  naturality _ _ _ := rfl

def gather (f : J → (X ⟶ Y)) : copies J X ⟶ Y where
  app t x := (f x.1).app t x.2
  naturality _ _ φ := by funext x;exact congrFun ((f x.1).naturality φ) x.2

theorem tag_gather (f : J → (X ⟶ Y)) (j : J) : tag X j ≫ gather f = f j := rfl

def coproduct (J : Type u) (X : SSet.{u+1}) :
    IsColimit (Cofan.mk (copies J X) (tag X)) :=
  mkCofanColimit _ (fun z => gather z.inj) (fun _ _ => rfl) (by
    intro z g e
    apply NatTrans.ext
    funext t x
    exact congrFun (NatTrans.congr_app (e x.1) t) x.2)

def repeatMap (J : Type u) (p : X ⟶ Y) : copies J X ⟶ copies J Y :=
  gather (fun j => p ≫ tag Y j)

instance repeat_mono (J : Type u) (p : X ⟶ Y) [Mono p] : Mono (repeatMap J p) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro t
  apply (mono_iff_injective _).mpr
  intro x y h
  change (x.1,p.app t x.2) = (y.1,p.app t y.2) at h
  exact Prod.ext (Prod.mk.inj h).1
    ((mono_iff_injective (p.app t)).mp ((NatTrans.mono_iff_mono_app p).mp inferInstance t)
      (Prod.mk.inj h).2)

end GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
