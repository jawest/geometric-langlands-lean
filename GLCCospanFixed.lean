import GLCCospanReflection
import GLCSpanUnder

/-!
# The fixed-source fiber of a cospan

An n-simplex consists of two actual (n+2)-simplices with common
Δ[n] ⋆ Δ[0], trailing edges f and g and constant initial block K.
Reflection identifies the whole simplicial set with the reversed
fixed-target span fiber in the enriched opposite.
-/
open CategoryTheory Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Reflection
open Corner Right Span
variable {m n : ℕ} {i j l : V.{u} n} {t : SimplexCategoryᵒᵖ}
variable {C : Type v} [Category.{u} C] [SimplicialCategory C]

section
variable {S R : SSet.{u}} {f g : S _⦋1⦌} {K : S _⦋0⦌}
  {a b : R _⦋1⦌} {L : R _⦋0⦌}

def fiberMap (p : S ⟶ R) (ef : p.app _ f = a) (eg : p.app _ g = b)
    (eK : p.app _ K = L) : Span.fiber f g K ⟶ Span.fiber a b L where
  app t x := {
    left := {
      val := p.app _ x.left.val
      front := (congrFun (p.naturality _) x.left.val).symm.trans
        ((congrArg (p.app _) x.left.front).trans ef)
      back := (congrFun (p.naturality _) x.left.val).symm.trans
        ((congrArg (p.app _) x.left.back).trans ((congrFun (p.naturality _) K).trans
          (congrArg _ eK))) }
    right := {
      val := p.app _ x.right.val
      front := (congrFun (p.naturality _) x.right.val).symm.trans
        ((congrArg (p.app _) x.right.front).trans eg)
      back := (congrFun (p.naturality _) x.right.val).symm.trans
        ((congrArg (p.app _) x.right.back).trans ((congrFun (p.naturality _) K).trans
          (congrArg _ eK))) }
    shared := (congrFun (p.naturality _) x.left.val).symm.trans
      ((congrArg (p.app _) x.shared).trans (congrFun (p.naturality _) x.right.val)) }
  naturality _ _ θ := by
    funext x
    apply Pair.ext <;> apply Wing.ext
    · exact congrFun (p.naturality (shift (shift (turn (arr θ.unop)))).op) x.left.val
    exact congrFun (p.naturality (shift (shift (turn (arr θ.unop)))).op) x.right.val

private theorem undo (p : S ≅ R) {t : SimplexCategoryᵒᵖ} (x : S.obj t) :
    p.inv.app t (p.hom.app t x) = x := congrFun (NatTrans.congr_app p.hom_inv_id t) x

def fiberIso (p : S ≅ R) (ef : p.hom.app _ f = a) (eg : p.hom.app _ g = b)
    (eK : p.hom.app _ K = L) : Span.fiber f g K ≅ Span.fiber a b L where
  hom := fiberMap p.hom ef eg eK
  inv := fiberMap p.inv (ef ▸ undo p f) (eg ▸ undo p g) (eK ▸ undo p K)
  hom_inv_id := by
    apply NatTrans.ext
    funext t x
    apply Pair.ext <;> apply Wing.ext
    · exact undo p x.left.val
    exact undo p x.right.val
  inv_hom_id := by
    apply NatTrans.ext
    funext t x
    apply Pair.ext <;> apply Wing.ext
    · exact undo p.symm x.left.val
    exact undo p.symm x.right.val

/-- Reverse the join order on both the ambient simplicial set and the parameter. -/
abbrev cones (f g : S _⦋1⦌) (K : S _⦋0⦌) : SSet.{u} :=
  Span.fiber (S := reverse S) f g K

theorem cone_faces (x : (cones f g K) _⦋n⦌) :
    S.map (turn (base n)).op x.left.val = f ∧ S.map (turn (base n)).op x.right.val = g ∧
    S.map (turn (seam n)).op x.left.val = S.map (turn (seam n)).op x.right.val ∧
    S.map (turn (tailBlock n)).op x.left.val = S.map (SimplexCategory.const _ ⦋0⦌ 0).op K ∧
    S.map (turn (tailBlock n)).op x.right.val = S.map (SimplexCategory.const _ ⦋0⦌ 0).op K :=
  ⟨x.left.front,x.right.front,x.shared,x.left.back,x.right.back⟩

theorem cone_indices (n : ℕ) (i : Fin (n+1)) (d : Fin 2) :
    ((turn (tailBlock n)).toOrderHom i).val = i.val ∧
    ((turn (base n)).toOrderHom d).val = n+1+d.val ∧
    ((turn (seam n)).toOrderHom i.castSucc).val = i.val ∧
    ((turn (seam n)).toOrderHom (Fin.last (n+1))).val = n+2 := by
  simp [turn,tailBlock,base,seam,shift,Fin.rev_castSucc,Fin.rev_last]
  omega

end

def cospanIso {X Y Z : C} (f : X ⟶ Y) (g : Z ⟶ Y) (K : C) :
    cones (edge f) (edge g) (point K) ≅
      Span.fiber (edge f.op) (edge g.op) (point (op K)) :=
  fiberIso (nerveIso C) (opposite_edge f) (opposite_edge g) (opposite_point K)

end GLCFoundations.CoherentNerve.Reflection
