import GLCSpanContract

/-! # Pointwise Mal'cev operations on coherent joins -/
open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span.Under
open Corner Right
variable {n m l : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  {F G Z P T : C} {f : F ⟶ G} {g : F ⟶ Z}

def Malcev.combine {X Y : SSet.{u}} (M : Malcev Y) (a b c : X ⟶ Y) : X ⟶ Y where
  app t x := M.op (a.app t x) (b.app t x) (c.app t x)
  naturality t s θ := by
    funext x
    change M.op (a.app s (X.map θ x)) (b.app s (X.map θ x)) (c.app s (X.map θ x)) = _
    have h (q : X ⟶ Y) : q.app s (X.map θ x) = Y.map θ (q.app t x) := congrFun (q.naturality θ) x
    rw [h,h,h,M.natural]
    rfl

structure LinearSide (f : F ⟶ G) (T : C) where
  A : Malcev (sHom G T)
  B : Malcev (sHom F T)
  compat : ∀ {t} (a b c : (sHom G T).obj t),
    let r := fun x => (sHomComp F G T).app t ((eHomEquiv SSet f).app t PUnit.unit,x)
    B.op (r a) (r b) (r c) = r (A.op a b c)

namespace LinearSide
variable (L : LinearSide f T) (a b c : Side f T n)

def recipe : Recipe f T n where
  legMap := {
    maps := fun i => L.A.combine (arm a i) (arm b i) (arm c i)
    prepend := by
      intro i j t p q
      dsimp only [Malcev.combine,arm]
      rw [value_join,value_join,value_join] }
  path i := L.B.combine (track a i) (track b i) (track c i)
  compat := by
    intro i j t p q r
    dsimp only [Malcev.combine,track]
    rw [value_join,value_join,value_join]
  finish := by
    intro i t p
    dsimp only [Malcev.combine]
    rw [track_end,track_end,track_end]
    exact L.compat _ _ _

def mix := (L.recipe a b c).build

theorem mix_left : L.mix a a b = b := by
  apply side_ext
  · intro i
    rw [mix, Recipe.arm_build]
    apply NatTrans.ext
    funext t x
    exact L.A.left _ _
  intro i
  rw [mix, Recipe.track_build]
  apply NatTrans.ext
  funext t x
  exact L.B.left _ _

theorem mix_right : L.mix a b b = a := by
  apply side_ext
  · intro i
    rw [mix, Recipe.arm_build]
    apply NatTrans.ext
    funext t x
    exact L.A.right _ _
  intro i
  rw [mix, Recipe.track_build]
  apply NatTrans.ext
  funext t x
  exact L.B.right _ _

theorem mix_pull (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    L.mix (a.pull (turn θ)) (b.pull (turn θ)) (c.pull (turn θ)) = (L.mix a b c).pull (turn θ) := by
  apply side_ext
  · intro i
    rw [arm_pull,mix,mix, Recipe.arm_build, Recipe.arm_build]
    dsimp only [recipe]
    rw [arm_pull,arm_pull,arm_pull]
    rfl
  intro i
  rw [track_pull,mix,mix,Recipe.track_build, Recipe.track_build]
  dsimp only [recipe]
  rw [track_pull,track_pull,track_pull]
  rfl

variable (R : LinearSide g T) (h : L.B = R.B)
include h in
def pair (x y z : Data f g T n) : Data f g T n where
  left := L.mix x.left y.left z.left
  right := R.mix x.right y.right z.right
  shared := by
    apply seam_eq
    intro i t p
    rw [mix,mix,Recipe.track_build,Recipe.track_build]
    dsimp only [recipe,Malcev.combine]
    rw [track_shared,track_shared,track_shared,h]

include h in
def malcev : Malcev (fiber (edge f) (edge g) (point T)) where
  op {t} := L.pair (n := t.unop.len) R h
  natural θ x y z := Pair.ext
    (L.mix_pull x.left y.left z.left (arr θ.unop)) (R.mix_pull x.right y.right z.right (arr θ.unop))
  left _ _ := Pair.ext (L.mix_left _ _) (R.mix_left _ _)
  right _ _ := Pair.ext (L.mix_right _ _) (R.mix_right _ _)

end LinearSide
end GLCFoundations.CoherentNerve.Span.Under
