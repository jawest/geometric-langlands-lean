import GLCTailChartTest
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Ray
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
open Straight
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ}
variable {D E : ℕ ⥤ SSet.{u}}

/-- Extend both endpoint motions of a path, fixing the whole old path
over a prescribed subcomplex, including paths that are not constant. -/
theorem move [SSet.KanComplex Y] (A : P.Subcomplex) (l : P ⊗ I ⟶ Y)
    (a : Fin 2 → (P ⊗ I ⟶ Y)) (e : ∀ j, endpoint _ 0 ≫ a j = endpoint _ j ≫ l)
    (h : ∀ j, Fixed A (a j)) :
    ∃ H : (P ⊗ I) ⊗ I ⟶ Y, turn P 0 ≫ H = l ∧
      (∀ j, endpoint _ j ≫ H = a j) ∧
      ∀ t (x : A.obj t) i, H.app t ((x.val,clock t 1),i) = l.app t (x.val,i) := by
  let w (t) (z : (wall A).obj t) (i : I.obj t) :=
    if b : z.val ∈ (Rim P).obj t then (a (Cylinder.side b)).app t (z.val.1,i)
    else l.app t z.val
  have border (t) (z : (wall A).obj t) (i) (j) (b : z.val.2 = clock t j) :
      w t z i = (a j).app t (z.val.1,i) := by
    unfold w
    rw [dif_pos (show z.val ∈ (Rim P).obj t from ⟨j,b⟩),Cylinder.side_eq _ b]
  have keep (t) (z : (wall A).obj t) (i) (b : z.val.1 ∈ A.obj t) :
      w t z i = l.app t z.val := by
    unfold w
    split
    next q =>
      exact (h _ t ⟨_,b⟩ i).trans ((congrFun (NatTrans.congr_app (e _) t) z.val.1).trans
        (congrArg (fun r => l.app t (z.val.1,r)) q.choose_spec.symm))
    rfl
  let v : (wall A : SSet) ⊗ I ⟶ Y := {
    app t x := w t x.1 x.2
    naturality := by
      intro t s φ
      funext x
      obtain ⟨z,i⟩ := x
      change w s ((wall A : SSet).map φ z) (I.map φ i) = Y.map φ (w t z i)
      rcases z.property with b|⟨j,b⟩
      · rw [keep _ _ _ b,keep s ((wall A : SSet).map φ z) _ (A.map φ b)]
        exact congrFun (l.naturality φ) z.val
      rw [border t z i j b,border s ((wall A : SSet).map φ z) _ j (congrArg (I.map φ) b)]
      exact congrFun ((a j).naturality φ) (z.val.1,i) }
  obtain ⟨W,s0,r⟩ := forward (wall A) l v (by
    intro t z
    rcases z.property with b|⟨j,b⟩
    · exact keep _ _ _ b
    exact (border t z _ j b).trans ((congrFun (NatTrans.congr_app (e j) t) z.val.1).trans
      (congrArg (fun i => l.app t (z.val.1,i)) b.symm)))
  refine ⟨exchange P I I ≫ W,NatTrans.ext (funext fun t => funext fun x => s0 t x),?_,?_⟩
  · intro j
    apply NatTrans.ext
    funext t x
    let q : (wall A).obj t := ⟨(x.1,clock t j),Or.inr ⟨j,rfl⟩⟩
    exact (r t q x.2).trans (border t q x.2 j rfl)
  intro t x i
  let q : (wall A).obj t := ⟨(x.val,i),Or.inl x.property⟩
  exact (r t q _).trans (keep t q _ x.property)

end GLCFoundations.Spaces.Ray
