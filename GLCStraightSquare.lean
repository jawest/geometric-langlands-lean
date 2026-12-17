import GLCStraightFamily
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Straight
open CoherentNerve.Span (clock)
open EndpointPath (I run transpose run_pre run_transpose run_eval run_injective)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
variable {Z : ℕ → SSet.{u}} {r : ∀ i, Z (i+1) ⟶ Z i}

def fst (P : SSet.{u}) : P ⊗ I ⟶ P where
  app _ x := x.1
  naturality _ _ _ := rfl

def Fixed (A : P.Subcomplex) (l : P ⊗ I ⟶ Y) : Prop :=
  ∀ t (x : A.obj t) i, l.app t (x.val,i) = l.app t (x.val,clock t 0)

def wall (A : P.Subcomplex) : (P ⊗ I : SSet).Subcomplex where
  obj t x := x.1 ∈ A.obj t ∨ x ∈ (Cylinder.sides P).obj t
  map φ _ h := h.imp (fun z => A.map φ z) (fun z => (Cylinder.sides P).map φ z)

variable (A : P.Subcomplex) (l g : P ⊗ I ⟶ Y)

/-- A square with prescribed left and bottom edges, stationary top edge,
and constant restriction over A. The remaining edge is free. -/
theorem square [SSet.KanComplex Y] (e : endpoint P 0 ≫ l = endpoint P 0 ≫ g)
    (hl : Fixed A l) (hg : Fixed A g) :
    ∃ H : (P ⊗ I) ⊗ I ⟶ Y, endpoint _ 0 ≫ H = l ∧
      endpoint P 0 ▷ I ≫ H = g ∧
      endpoint P 1 ▷ I ≫ H = fst P ≫ endpoint P 1 ≫ l ∧
      ∀ t (x : A.obj t) i j, H.app t ((x.val,i),j) = l.app t (x.val,clock t 0) := by
  let w (t) (x : (wall A).obj t) (j : I.obj t) :=
    if x.val.2 = clock t 0 then g.app t (x.val.1,j) else l.app t x.val
  have low (t) (x : (wall A).obj t) (j) (q : x.val.2 = clock t 0) :
      w t x j = g.app t (x.val.1,j) := if_pos q
  have high (t) (x : (wall A).obj t) (j) (q : x.val.2 = clock t 1) :
      w t x j = l.app t x.val := by
    apply if_neg
    intro h
    exact (by decide : (1 : Fin 2) ≠ 0) (congrArg (fun v : I.obj t => v.down.toOrderHom 0) (q.symm.trans h))
  have old (t) (x : (wall A).obj t) (j) (hx : x.val.1 ∈ A.obj t) :
      w t x j = l.app t x.val := by
    unfold w
    split
    · exact (hg t ⟨_,hx⟩ j).trans ((congrFun (NatTrans.congr_app e t) x.val.1).symm.trans
        (hl t ⟨_,hx⟩ x.val.2).symm)
    rfl
  let v : (wall A : SSet) ⊗ I ⟶ Y := {
    app t z := w t z.1 z.2
    naturality := by
      intro t s φ
      funext z
      obtain ⟨x,j⟩ := z
      change w s ((wall A : SSet).map φ x) (I.map φ j) = Y.map φ (w t x j)
      rcases x.property with h|⟨i,hi⟩
      · rw [old _ _ _ h,old s ((wall A : SSet).map φ x) _ (A.map φ h)]
        exact congrFun (l.naturality φ) x.val
      fin_cases i
      · rw [low _ _ _ hi,low s ((wall A : SSet).map φ x) _ (congrArg (I.map φ) hi)]
        exact congrFun (g.naturality φ) (x.val.1,j)
      rw [high _ _ _ hi,high s ((wall A : SSet).map φ x) _ (congrArg (I.map φ) hi)]
      exact congrFun (l.naturality φ) x.val }
  have start (t) (x : (wall A).obj t) : v.app t (x,clock t 0) = l.app t x.val := by
    change w t x _ = _
    unfold w
    split
    next h =>
      exact (congrFun (NatTrans.congr_app e t) x.val.1).symm.trans
        (congrArg (fun j => l.app t (x.val.1,j)) h.symm)
    rfl
  obtain ⟨H,q,r⟩ := forward (wall A) l v start
  refine ⟨H,NatTrans.ext (funext fun t => funext (q t)),?_,?_,?_⟩
  · apply NatTrans.ext
    funext t z
    let x : (wall A).obj t := ⟨(z.1,clock t 0),Or.inr ⟨0,rfl⟩⟩
    exact (r t x z.2).trans (low t x z.2 rfl)
  · apply NatTrans.ext
    funext t z
    let x : (wall A).obj t := ⟨(z.1,clock t 1),Or.inr ⟨1,rfl⟩⟩
    exact (r t x z.2).trans (high t x z.2 rfl)
  intro t x i j
  let y : (wall A).obj t := ⟨(x.val,i),Or.inl x.property⟩
  exact (r t y j).trans ((old t y j x.property).trans (hl t x i))

end GLCFoundations.Spaces.Straight
