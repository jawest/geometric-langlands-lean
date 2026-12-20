import GLCLiftWindowCell
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
universe u
namespace GLCFoundations.LiftWindow
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly FilteredField
open CommaFinal (act)
open ApexNet (start start_zero start_face fill)
open Cylinder (Cell)
variable {P S : SSet.{u+1}} {J : Type u} [PartialOrder J] {t s : SimplexCategoryᵒᵖ} {n m : ℕ}

open MonoidalCategory EndpointPath PathExtension

variable {r q : ℕ}

def nodes {i : J} (x : ComposableArrows (Down i) r)
    (y : ComposableArrows J n) (a : Idx (n+r+1)) : J :=
  if h : a.val < r+1 then (x.obj ⟨a.val,h⟩).val else
    y.obj ⟨a.val-(r+1),by have ha : a.val < n+r+1+1 := a.isLt;omega⟩

theorem left {i : J} (x : ComposableArrows (Down i) r)
    (y : ComposableArrows J n) (a : Idx r) :
    nodes x y (val (front r n) a) = (x.obj a).val := by simp [nodes,val,front]

theorem right {i : J} (x : ComposableArrows (Down i) r)
    (y : ComposableArrows J n) (a : Idx n) :
    nodes x y (val (back r n) a) = y.obj a := by simp [nodes,val,back]

def chain {i : J} (x : ComposableArrows (Down i) r)
    (y : ComposableArrows J n) (l : i ≤ y.obj 0) : ComposableArrows J (n+r+1) where
  obj := nodes x y
  map {a b} f := homOfLE (by
    have h := leOfHom f
    rcases blocks (p:=r) (n:=n) a with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
      rcases blocks (p:=r) (n:=n) b with ⟨b,rfl⟩|⟨b,rfl⟩
    · rw [left,left]
      exact leOfHom (x.map (homOfLE h))
    · rw [left,right]
      exact le_trans (show (x.obj a).val ≤ i from (x.obj a).property)
        (l.trans (leOfHom (y.map (homOfLE (Fin.zero_le b)))))
    · exact (not_le_of_gt (separated b a) h).elim
    rw [right,right]
    exact leOfHom (y.map (homOfLE (Nat.le_of_add_le_add_left
      (show r+1+a.val ≤ r+1+b.val from h)))))

def tint (b : ⦋n⦌ ⟶ ⦋1⦌) (r : ℕ) : block r n ⟶ ⦋1⦌ :=
  casesMap (SimplexCategory.const _ _ 0) b
    (fun _ _ => Fin.zero_le _)

theorem left_tint (b : ⦋n⦌ ⟶ ⦋1⦌) (a : Idx r) : val (tint b r) (val (front r n) a) = 0 := by
  rw [tint,cases_front]; rfl
theorem right_tint (b : ⦋n⦌ ⟶ ⦋1⦌) (a : Idx n) : val (tint b r) (val (back r n) a) = val b a := by
  rw [tint,cases_back]

abbrev Box (J : Type u) [SmallCategory J] : SSet.{u+1} := shape J ⊗ I

def paint (b : ⦋n⦌ ⟶ ⦋1⦌) {i : J} (x : ComposableArrows (Down i) r)
    (y : ComposableArrows J n) (l : i ≤ y.obj 0) : Box J _⦋n+r+1⦌ :=
  (ULift.up (chain x y l), ULift.up (tint b r))

theorem two (b : ⦋n⦌ ⟶ ⦋1⦌) {i j : J} (x : ComposableArrows (Down i) r)
    (y : ComposableArrows J n) (l : i ≤ y.obj 0) (x' : ComposableArrows (Down j) q)
    (y' : ComposableArrows J m) (l' : j ≤ y'.obj 0)
    (f : ⦋q⦌ ⟶ ⦋r⦌) (g : ⦋m⦌ ⟶ ⦋n⦌)
    (hx : ∀ a, (x.obj (val f a)).val = (x'.obj a).val)
    (hy : ∀ a, y.obj (val g a) = y'.obj a) :
    (Box J).map (both f g).op (paint b x y l) = paint (g ≫ b) x' y' l' := by
  apply Prod.ext
  · apply ULift.ext
    refine ComposableArrows.ext (fun a => ?_) (fun _ _ => Subsingleton.elim _ _)
    change nodes x y (val (both f g) a) = nodes x' y' a
    rcases blocks (n:=m) (p:=q) a with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [both_front,left,left,hx]
    rw [both_back,right,right,hy]
  apply ULift.ext
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
  change val (tint b r) (val (both f g) a) = val (tint (g ≫ b) q) a
  rcases blocks (n:=m) (p:=q) a with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [both_front,left_tint,left_tint]
  rw [both_back,right_tint,right_tint];rfl

end GLCFoundations.LiftWindow
