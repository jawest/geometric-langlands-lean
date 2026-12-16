import GLCCospanSource
import GLCSpanConeInitial

/-!
# The full category of cones on a cospan

Reflecting twice recovers both joined simplices with their shared face.
We track all ordinal maps and the opposite inner horn index.
-/
open CategoryTheory Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Reflection
open Right Span Span.Under
variable {S R : SSet.{u}} {m n : ℕ}

theorem turn_face (i : Fin (n+2)) : turn (SimplexCategory.δ i) = SimplexCategory.δ i.rev := by
  ext r : 3
  exact (Fin.succAbove_rev_left i r).symm

theorem reverse_face (i : Fin (n+2)) (x : S _⦋n+1⦌) :
    (reverse S).δ i x = S.δ i.rev x := by
  change S.map (turn (SimplexCategory.δ i)).op x = _
  rw [turn_face]
  rfl

theorem reverse_filler [SSet.Quasicategory S] {i : Fin (n+3)}
    (w : Fan (reverse S) i) (h₀ : 0 < i) (hn : i < Fin.last (n+2)) :
    ∃ x, w.Matches x := by
  have h (j : Fin (n+3)) (e : j ≠ i.rev) : j.rev ≠ i := by
    intro p
    apply e
    rw [← p,Fin.rev_rev]
  let z : Fan S i.rev := {
    face j e := w.face j.rev (h j e)
    overlap := by
      intro a b hab ha hb
      have e := w.overlap b.rev a.rev (Fin.rev_le_rev.mpr hab)
        (by rw [← Fin.rev_succ]; exact h _ hb) (by rw [← Fin.rev_castSucc]; exact h _ ha)
      rw [reverse_face,reverse_face,Fin.rev_rev,Fin.rev_rev] at e
      simp only [Fin.rev_castSucc,Fin.rev_succ]
      exact e.symm }
  obtain ⟨x,hx⟩ := z.fill (by simpa using Fin.rev_lt_rev.mpr hn)
    (by simpa using Fin.rev_lt_rev.mpr h₀)
  refine ⟨x,fun j hj => ?_⟩
  have e := hx j.rev (fun r => hj (Fin.rev_injective r))
  rw [reverse_face]
  change S.δ j.rev x = w.face j hj
  simpa only [z,Fin.rev_rev] using e

theorem reverse_quasi (S : SSet.{u}) [SSet.Quasicategory S] : SSet.Quasicategory (reverse S) := by
  apply SSet.quasicategory_of_filler
  intro n i a h₀ hn
  exact reverse_filler (Fan.read a) h₀ hn

theorem over_quasi (f g : S _⦋1⦌) [SSet.Quasicategory S] :
    SSet.Quasicategory (over f g) := by
  letI := reverse_quasi S
  letI := Under.quasicategory (X := reverse S) f g
  exact reverse_quasi _

def unreverse (S : SSet.{u}) : reverse (reverse S) ≅ S where
  hom := {
    app _ x := x
    naturality := by
      intro r s θ
      funext x
      change S.map (turn (turn (arr θ.unop))).op x = _
      rw [turn_turn]
      rfl }
  inv := {
    app _ x := x
    naturality := by
      intro r s θ
      funext x
      change S.map (arr θ.unop).op x = S.map (turn (turn (arr θ.unop))).op x
      rw [turn_turn] }
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {f g : S _⦋1⦌} {a b : R _⦋1⦌}

def joinedMap (p : S ⟶ R) (ef : p.app _ f = a) (eg : p.app _ g = b) :
    under f g ⟶ under a b where
  app _ x := {
    left := p.app _ x.left
    right := p.app _ x.right
    front := (congrFun (p.naturality _) x.left).symm.trans
      ((congrArg (p.app _) x.front).trans ef)
    other := (congrFun (p.naturality _) x.right).symm.trans
      ((congrArg (p.app _) x.other).trans eg)
    shared := (congrFun (p.naturality _) x.left).symm.trans
      ((congrArg (p.app _) x.shared).trans (congrFun (p.naturality _) x.right)) }
  naturality _ _ θ := by
    funext x
    exact Joined.ext (congrFun (p.naturality (shift (shift (arr θ.unop))).op) x.left)
      (congrFun (p.naturality (shift (shift (arr θ.unop))).op) x.right)

private theorem cancel (p : S ≅ R) {t : SimplexCategoryᵒᵖ} (x : S.obj t) :
    p.inv.app t (p.hom.app t x) = x := congrFun (NatTrans.congr_app p.hom_inv_id t) x

def joinedIso (p : S ≅ R) (ef : p.hom.app _ f = a) (eg : p.hom.app _ g = b) :
    under f g ≅ under a b where
  hom := joinedMap p.hom ef eg
  inv := joinedMap p.inv (ef ▸ cancel p f) (eg ▸ cancel p g)
  hom_inv_id := by
    apply NatTrans.ext
    funext t x
    exact Joined.ext (cancel p x.left) (cancel p x.right)
  inv_hom_id := by
    apply NatTrans.ext
    funext t x
    exact Joined.ext (cancel p.symm x.left) (cancel p.symm x.right)

variable {C : Type v} [Category.{u} C] [SimplicialCategory C] {X Y Z : C}

def overIso (f : X ⟶ Y) (g : Z ⟶ Y) :
    reverse (over (edge f) (edge g)) ≅ under (edge f.op) (edge g.op) :=
  unreverse _ ≪≫ joinedIso (nerveIso C) (opposite_edge f) (opposite_edge g)

theorem overIso_vertex (f : X ⟶ Y) (g : Z ⟶ Y) (K : C)
    (d : (cones (edge f) (edge g) (point K)) _⦋0⦌) :
    (overIso f g).hom.app (op ⦋0⦌) (Under.vertex d) =
      Under.vertex ((cospanIso f g K).hom.app _ d) := rfl

end GLCFoundations.CoherentNerve.Reflection
