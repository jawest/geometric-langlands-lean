import GLCSpanRebuild

/-! # Contracting the varying-tip coordinates

Filter each subset by the upper set of vertices selected by the
interval parameter. This respects the prefix relation even when
the filtered flag passes through the empty subset.
-/
open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span.Under
open Corner Right
variable {n m l : ℕ} {t s : SimplexCategoryᵒᵖ}


open EndpointPath PathExtension

abbrev Time (n : ℕ) := ⦋n⦌ ⟶ ⦋1⦌

def select (b : Time n) : Box.{u} n ⟶ Box.{u} n where
  app _ a := ⟨fun r => {i | i ∈ a r ∧ b.toOrderHom i.down = 1},
    fun _ _ e _ h => ⟨a.monotone e h.1,h.2⟩⟩
  naturality _ _ _ := rfl

theorem select_image (b : Time n) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    select.{u} (θ ≫ b) ≫ image θ = image θ ≫ select b := by
  apply NatTrans.ext
  funext t a
  apply OrderHom.ext
  funext r
  ext i
  exact ⟨by rintro ⟨j,⟨e,h⟩,rfl⟩; exact ⟨⟨j,e,rfl⟩,h⟩,
    by rintro ⟨⟨j,e,rfl⟩,h⟩; exact ⟨j,⟨e,h⟩,rfl⟩⟩

theorem select_end : select.{u} (SimplexCategory.const ⦋n⦌ ⦋1⦌ 1) = 𝟙 _ := by
  apply NatTrans.ext
  funext t a
  apply OrderHom.ext
  funext r
  ext i
  exact ⟨fun p => p.1,fun p => ⟨p,rfl⟩⟩

theorem select_start (a : (Box.{u} n).obj t) :
    (select (SimplexCategory.const ⦋n⦌ ⦋1⦌ 0)).app t a = empty n t := by
  apply OrderHom.ext
  funext r
  ext i
  exact iff_of_false (fun p => (by decide : (0 : Fin 2) ≠ 1) p.2) (fun e => e.elim)

theorem select_empty (b : Time n) : (select.{u} b).app t (empty n t) = empty n t := by
  apply OrderHom.ext
  funext r
  ext i
  exact iff_of_false (fun p => p.1.elim) (fun e => e.elim)

theorem Coherent.select_pre {K : SSet.{u}} {A : Box.{u} n ⟶ K} (h : Coherent A)
    (b : Time n) : Coherent (select b ≫ A) := by
  intro t x y i hx hy e
  change A.app t ((select b).app t x) = A.app t ((select b).app t y)
  by_cases p : b.toOrderHom i.down = 1
  · exact h _ _ i (fun r => ⟨hx r,p⟩) (fun r => ⟨hy r,p⟩)
      (fun r j hj => and_congr_left' (e r j hj))
  apply congrArg (A.app t)
  apply OrderHom.ext
  funext r
  ext j
  rcases le_total i j with hj|hj
  · exact and_congr_left' (e r j hj)
  have k : b.toOrderHom j.down ≠ 1 := fun q =>
    p (le_antisymm (Fin.le_last _) (q.ge.trans (b.toOrderHom.monotone hj)))
  exact iff_of_false (fun u => k u.2) (fun u => k u.2)

open scoped Classical in
def lit (a : (Box.{u} n).obj t) : I.{u}.obj t :=
  SSet.stdSimplex.objMk ⟨fun r => if (a r).Nonempty then 1 else 0, by
    intro i j h
    dsimp only
    split
    next e => rw [if_pos (e.mono (a.monotone h))]
    next => exact Fin.zero_le _⟩

theorem lit_empty : lit (empty.{u} n t) = clock t 0 := by
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext r
  classical
  change (if (∅ : Set (V.{u} n)).Nonempty then (1 : Fin 2) else 0) = 0
  simp

theorem lit_image (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : (Box.{u} m).obj t) :
    lit ((image θ).app t a) = lit a := by
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext r
  classical
  change (if (act θ '' a r).Nonempty then (1 : Fin 2) else 0) =
    (if (a r).Nonempty then 1 else 0)
  simp

theorem lit_through {a : (Box.{u} n).obj t} {i : V.{u} n} (h : Through a i) :
    lit a = clock t 1 := by
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext r
  classical
  change (if (a r).Nonempty then (1 : Fin 2) else 0) = 1
  exact if_pos ⟨i,h r⟩

theorem lit_dark (a : (Box.{u} n).obj t) (h : (lit a).down.toOrderHom (Fin.last t.unop.len) ≠ 1) :
    a = empty n t := by
  classical
  have e : ¬(a (Fin.last t.unop.len)).Nonempty := by
    intro he
    apply h
    change (if (a (Fin.last t.unop.len)).Nonempty then (1 : Fin 2) else 0) = 1
    exact if_pos he
  apply OrderHom.ext
  funext r
  ext i
  exact iff_of_false (fun hi => e ⟨i,a.monotone (Fin.le_last _) hi⟩) (fun h => h.elim)

end GLCFoundations.CoherentNerve.Span.Under
