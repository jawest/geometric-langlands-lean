import GLCLayerPushout
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
open scoped Classical
variable {J : Type u} {S X Y K : SSet.{u+1}} {A : K.Subcomplex}
  {n m : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {E B : J → SSet.{u+1}} (p : ∀ j, E j ⟶ S) (q : ∀ j, B j ⟶ S)

/-- A family of simplices with a single common image in S. Keeping
that image explicitly also handles the empty family. -/
@[ext] structure Common (t : SimplexCategoryᵒᵖ) where
  tip : S.obj t
  part : ∀ j, (E j).obj t
  same : ∀ j, (p j).app t (part j) = tip

def bundle : SSet.{u+1} where
  obj := Common p
  map φ z := ⟨S.map φ z.tip,fun j => (E j).map φ (z.part j),fun j =>
    (congrFun ((p j).naturality φ) (z.part j)).trans (congrArg (S.map φ) (z.same j))⟩
  map_id _ := by
    funext z
    exact Common.ext (FunctorToTypes.map_id_apply _ _) (funext fun _ => FunctorToTypes.map_id_apply _ _)
  map_comp _ _ := by
    funext z
    exact Common.ext (FunctorToTypes.map_comp_apply _ _ _ _)
      (funext fun _ => FunctorToTypes.map_comp_apply _ _ _ _)

def proj (j : J) : bundle p ⟶ E j where
  app _ z := z.part j
  naturality _ _ _ := rfl

variable (a : ∀ j, E j ⟶ B j) (e : ∀ j, a j ≫ q j = p j)

def send (e : ∀ j, a j ≫ q j = p j) : bundle p ⟶ bundle q where
  app t z := ⟨z.tip,fun j => (a j).app t (z.part j),fun j =>
    (congrFun (NatTrans.congr_app (e j) t) (z.part j)).trans (z.same j)⟩
  naturality _ _ φ := by
    funext z
    exact Common.ext rfl (funext fun j => congrFun ((a j).naturality φ) (z.part j))

def liftAt (e : ∀ j, a j ≫ q j = p j) (z : Common q t)
    (x : ∀ j, (E j).obj t) (h : ∀ j, (a j).app t (x j) = z.part j) : Common p t :=
  ⟨z.tip,x,fun j => by rw [← e j,NatTrans.comp_app,types_comp_apply,h];exact z.same j⟩

theorem covers_send (e : ∀ j, a j ≫ q j = p j) (ha : ∀ j, Covers (a j)) :
    Covers (send p q a e) := by
  constructor
  · intro z
    choose x h using fun j => (ha j).point (z.part j)
    exact ⟨liftAt p q a e z x h,Common.ext rfl (funext h)⟩
  intro n w z hz
  have m (j : J) : ((w.map (proj p j)).map (a j)).Matches (z.part j) :=
    fun i => congrArg (fun y : Common q _ => y.part j) (hz i)
  choose x r h using fun j => (ha j).lift _ _ (m j)
  refine ⟨liftAt p q a e z x h,fun i => ?_,Common.ext rfl (funext h)⟩
  exact Common.ext (congrArg (fun y : Common q _ => y.tip) (hz i)) (funext fun j => r j i)

theorem out_covers {b : X _⦋0⦌} (h : Anchored b) : Covers (Cylinder.out b) := by
  constructor
  · intro y
    obtain ⟨v,r,s⟩ := h.edge y
    exact ⟨⟨v,(source_zero _).trans r⟩,s⟩
  intro n w z e
  let v := w.map (Cylinder.slice b).ι
  have m : v.Based b := fun j => (w.face j).property
  obtain ⟨l,r,s⟩ := h.fill v m z e
  have g := (source_tail (X := X) l).trans ((congrArg (Shell.source X n) (r 0)).trans (m 0))
  exact ⟨⟨l,g⟩,fun j => Subtype.ext (r j),s⟩

end GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
