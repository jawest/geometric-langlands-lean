import GLCLayerBundle
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
open scoped Classical
variable {J : Type u} {S X Y K : SSet.{u+1}} {A : K.Subcomplex}
  {n m : ℕ} {t s : SimplexCategoryᵒᵖ}
variable (d : copies J K ⟶ S)

abbrev part (j : J) := tag K j ≫ d
abbrev targets (j : J) := target (part d j)

/-- The full cocone space of a disjoint union, with the apex shared. -/
def split : under d ⟶ bundle (targets d) where
  app t x := ⟨x.tip,fun j => (restrict (tag K j) rfl).app t x,fun _ => rfl⟩
  naturality _ _ _ := rfl

def joinAt (z : Common (targets d) t) : ConeData d t.unop.len where
  tip := z.tip
  cells := gather (fun j => (z.part j).cells)
  base := by
    apply NatTrans.ext
    funext r x
    exact congrFun (NatTrans.congr_app (z.part x.1).base r) x.2
  tail := by
    apply NatTrans.ext
    funext r x
    exact (congrFun (NatTrans.congr_app (z.part x.1).tail r) x.2).trans (z.same x.1)

def join : bundle (targets d) ⟶ under d where
  app _ := joinAt d
  naturality _ _ _ := rfl

def decompose : under d ≅ bundle (targets d) where
  hom := split d
  inv := join d
  hom_inv_id := by
    apply NatTrans.ext
    funext t x
    apply ConeData.ext
    · rfl
    apply NatTrans.ext
    funext r z
    rfl
  inv_hom_id := by
    apply NatTrans.ext
    funext t z
    refine Common.ext rfl (funext fun j => ?_)
    exact ConeData.ext (z.same j).symm rfl

end GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
