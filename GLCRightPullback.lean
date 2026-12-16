import GLCRightComparison
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
/-! # The enriched flag model preserves pullbacks -/

open CategoryTheory Simplicial Opposite SimplicialCategory Limits
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Right
open Corner
variable {P A B D : SSet.{u}} {p : P ⟶ A} {q : P ⟶ B} {f : A ⟶ D} {g : B ⟶ D}
  (sq : IsPullback p q f g) {n : ℕ}

include sq in
private theorem point_ext {t : SimplexCategoryᵒᵖ} {x y : P.obj t}
    (h : p.app t x = p.app t y) (k : q.app t x = q.app t y) : x = y := by
  have e := sq.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj t)
  have he : (fun _ : P.obj t => x) = (fun _ => y) := by
    apply e.hom_ext (W := P.obj t)
    · exact funext fun _ => h
    · exact funext fun _ => k
  exact congrFun he x

include sq in
private theorem family_ext {x y : Family P n}
    (h : (flagsMap p).app (op ⦋n⦌) x = (flagsMap p).app (op ⦋n⦌) y)
    (k : (flagsMap q).app (op ⦋n⦌) x = (flagsMap q).app (op ⦋n⦌) y) : x = y := by
  apply Family.ext
  funext i
  apply sq.hom_ext
  · exact congrArg (fun z : Family A n => z.maps i) h
  · exact congrArg (fun z : Family B n => z.maps i) k

variable (s : PullbackCone (flagsMap f) (flagsMap g))

private def assemble (t : SimplexCategoryᵒᵖ) (a : s.pt.obj t) : Family P t.unop.len := by
  let x : Family A t.unop.len := s.fst.app t a
  let y : Family B t.unop.len := s.snd.app t a
  have w (i : V.{u} t.unop.len) : x.maps i ≫ f = y.maps i ≫ g :=
    congrArg (fun z : Family D t.unop.len => z.maps i)
      (congrFun (NatTrans.congr_app s.condition t) a)
  refine ⟨fun i => sq.lift _ _ (w i), ?_⟩
  intro i j l b c
  apply point_ext sq
  · change (sq.lift _ _ (w i) ≫ p).app l (join b c) = (sq.lift _ _ (w j) ≫ p).app l c
    rw [sq.lift_fst, sq.lift_fst, x.prepend]
  · change (sq.lift _ _ (w i) ≫ q).app l (join b c) = (sq.lift _ _ (w j) ≫ q).app l c
    rw [sq.lift_snd, sq.lift_snd, y.prepend]

private theorem fst (t : SimplexCategoryᵒᵖ) (a : s.pt.obj t) :
    (flagsMap p).app t (assemble sq s t a) = s.fst.app t a := by
  apply Family.ext
  funext i
  exact sq.lift_fst _ _ _

private theorem snd (t : SimplexCategoryᵒᵖ) (a : s.pt.obj t) :
    (flagsMap q).app t (assemble sq s t a) = s.snd.app t a := by
  apply Family.ext
  funext i
  exact sq.lift_snd _ _ _

private def lift : s.pt ⟶ flags P where
  app := assemble sq s
  naturality t l θ := by
    funext a
    apply family_ext (n := l.unop.len) sq
    · exact (fst sq s l _).trans ((congrFun (s.fst.naturality θ) a).trans
        ((congrArg ((flags A).map θ) (fst sq s t a).symm).trans
          (congrFun ((flagsMap p).naturality θ) _).symm))
    · exact (snd sq s l _).trans ((congrFun (s.snd.naturality θ) a).trans
        ((congrArg ((flags B).map θ) (snd sq s t a).symm).trans
          (congrFun ((flagsMap q).naturality θ) _).symm))

include sq in
theorem flags_pullback : IsPullback (flagsMap p) (flagsMap q) (flagsMap f) (flagsMap g) := by
  have e : flagsMap p ≫ flagsMap f = flagsMap q ≫ flagsMap g := by
    change flagsMap (p ≫ f) = flagsMap (q ≫ g)
    rw [sq.w]
  refine ⟨⟨e⟩, ⟨PullbackCone.IsLimit.mk _ (lift sq) ?_ ?_ ?_⟩⟩
  · intro s
    apply NatTrans.ext
    exact funext fun t => funext (fst sq s t)
  · intro s
    apply NatTrans.ext
    exact funext fun t => funext (snd sq s t)
  · intro s m h k
    apply NatTrans.ext
    funext t a
    apply family_ext (n := t.unop.len) sq
    · exact (congrFun (NatTrans.congr_app h t) a).trans (fst sq s t a).symm
    · exact (congrFun (NatTrans.congr_app k t) a).trans (snd sq s t a).symm

abbrev model : SSet.{u} ⥤ SSet.{max u v} := flagFunctor ⋙ SSet.uliftFunctor.{v}

include sq in
theorem model_pullback : IsPullback (model.{u,v}.map p) (model.map q)
    (model.map f) (model.map g) := by
  haveI := whiskeringRight_preservesLimitsOfShape (C := SimplexCategoryᵒᵖ)
    (J := WalkingCospan) CategoryTheory.uliftFunctor.{v,u}
  exact IsPullback.map ((whiskeringRight _ _ _).obj CategoryTheory.uliftFunctor.{v,u})
    (flags_pullback sq)

end GLCFoundations.CoherentNerve.Right
