import GLCDoubleRectPaste
import GLCDoubleRectAttach
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.DoubleRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

local notation "N" => LinearPost.nerve k

abbrev turn (a : N _⦋2⦌) := bridge (short12 a) (first a)

/-- Two four-simplices with a common central face. The second
replacement is formed from this face, after the first insertion. -/
structure Panels (T : N _⦋3⦌) where
  strictDiagram : ComposableArrows (Obj k) 3
  left : N _⦋4⦌
  right : N _⦋4⦌
  seam : (N).δ 2 left = (N).δ 2 right
  top : (N).δ 1 right = T
  bottom : (N).δ 3 left = strict strictDiagram
  one : (N).δ 3 right = turn ((N).δ 2 T)
  two : (N).δ 0 left = turn ((N).δ 0 ((N).δ 2 right))

theorem assemble (T : N _⦋3⦌) : Nonempty (Panels T) := by
  letI : SSet.Quasicategory N := LinearPost.quasicategory k
  let a := (N).δ 2 T
  obtain ⟨r,rt,ra⟩ := upper T (turn a) (bridge_faces a).2.1
  let I := (N).δ 2 r
  let b := (N).δ 0 I
  have e : (N).δ 2 I = replacement a :=
    ((N).δ_comp_δ_apply (i := 2) (j := 2) (by decide) r).symm.trans
      ((congrArg ((N).δ 2) ra).trans (bridge_faces a).2.2.1)
  have overlap : (N).δ 0 (replacement a) = (N).δ 1 (replacement b) :=
    (congrArg ((N).δ 0) e.symm).trans
      (((N).δ_comp_δ_apply (i := 0) (j := 1) (by decide) I).trans (long_eq b).symm)
  obtain ⟨D,D0,D2⟩ := paste_replaced a b overlap
  obtain ⟨l,lb,li,ld⟩ := lower (turn b) I (strict D) (bridge_faces b).2.1.symm
    (D0.trans (bridge_faces b).2.2.1.symm) (D2.trans e.symm)
  exact ⟨⟨D,l,r,li,rt,ld,ra,lb⟩⟩

end GLCFoundations.DoubleRect
