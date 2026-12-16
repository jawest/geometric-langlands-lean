import GLCFiberRotationTransfer
import GLCCylinderPointwise

/-! # Detecting equivalences in the opposite homotopy category

Send paths in the reversed simplicial set to reversed paths, using
the opposite category to reverse the triangle relations. This lets us
test both kinds of apex in the original homotopy category.
-/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite Simplicial
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.Square
open Cylinder CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under CoherentNerve.Reflection
open scoped ReflQuiver
open SSet.Truncated
variable {S T : SSet.{u}}

theorem iso_map (p : S ⟶ T) (e : S _⦋1⦌) (h : IsIso (classOf S e)) :
    IsIso (classOf T (p.app _ e)) := by
  let a := (SSet.oneTruncation₂.map ((SSet.truncation 2).map p)).map (Cylinder.arrow S e)
  apply (ConeRotation.gen_iff (X := T) a).mpr
  change IsIso ((SSet.hoFunctor.map p).map (classOf S e))
  infer_instance

def flip {x y : Ho.V (reverse S)} (a : x ⟶ y) :
    (show Ho.V S from y) ⟶ (show Ho.V S from x) :=
  ⟨a.edge,(reverse_face (S := S) 0 a.edge).symm.trans a.tgt_eq,
    (reverse_face (S := S) 1 a.edge).symm.trans a.src_eq⟩

theorem reverse_id (x : S _⦋0⦌) : (reverse S).σ 0 x = S.σ 0 x := by
  change S.map (turn (SimplexCategory.σ 0)).op x = _
  rw [show turn (SimplexCategory.σ (0 : Fin 1)) = SimplexCategory.σ 0 from
    by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _]
  rfl

private def edges (S : SSet.{u}) :
    Ho.V (reverse S) ⥤q (SSet.hoFunctor.obj S)ᵒᵖ where
  obj x := op (Ho.obj (X := S) x)
  map a := (Ho.gen (flip (S := S) a)).op

private def free (S : SSet.{u}) :
    Cat.FreeRefl (Ho.V (reverse S)) ⥤ (SSet.hoFunctor.obj S)ᵒᵖ :=
  CategoryTheory.Quotient.lift Cat.FreeReflRel (Paths.lift (edges S)) (by
    intro x y f g h
    cases h
    rw [Paths.lift_toPath, Paths.lift_nil]
    change (Ho.gen (flip (S := S) (𝟙rq (show Ho.V (reverse S) from x)))).op = 𝟙 _
    have e : flip (S := S) (𝟙rq (show Ho.V (reverse S) from x)) = 𝟙rq (show Ho.V S from x) := by
      ext
      exact reverse_id (S := S) x
    rw [e,Ho.gen_id]
    rfl)

def reversedHo (S : SSet.{u}) :
    SSet.hoFunctor.obj (reverse S) ⥤ (SSet.hoFunctor.obj S)ᵒᵖ :=
  CategoryTheory.Quotient.lift HoRel₂ (free S) (by
    rintro _ _ _ _ ⟨a⟩
    change (Paths.lift (edges S)).map (ev02₂ a).toPath =
      (Paths.lift (edges S)).map ((ev01₂ a).toPath.cons (ev12₂ a))
    rw [Paths.lift_toPath, Paths.lift_cons, Paths.lift_toPath]
    let V := (SSet.truncation 2).obj (reverse S)
    exact congrArg Quiver.Hom.op (Ho.triangle (X := S) a
      (flip (S := S) (ev12₂ (V := V) a)) (flip (S := S) (ev01₂ (V := V) a))
      (flip (S := S) (ev02₂ (V := V) a))
      (reverse_face (S := S) 0 a).symm (reverse_face (S := S) 2 a).symm
      (reverse_face (S := S) 1 a).symm))

theorem reversed_gen {x y : Ho.V (reverse S)} (a : x ⟶ y) :
    (reversedHo S).map (Ho.gen a) = (Ho.gen (flip (S := S) a)).op := by
  change (Paths.lift (edges S)).map a.toPath = _
  rw [Paths.lift_toPath]
  rfl

theorem iso_unreverse (e : S _⦋1⦌) (h : IsIso (classOf (reverse S) e)) :
    IsIso (classOf S e) := by
  have h' : IsIso ((reversedHo S).map (Ho.gen (Cylinder.arrow (reverse S) e))) :=
    (reversedHo S).map_isIso (classOf (reverse S) e)
  rw [reversed_gen] at h'
  apply (ConeRotation.gen_iff (X := S) (flip (S := S) (Cylinder.arrow (reverse S) e))).mpr
  exact isIso_of_op _

theorem iso_reverse_iff (e : S _⦋1⦌) :
    IsIso (classOf (reverse S) e) ↔ IsIso (classOf S e) :=
  ⟨iso_unreverse e,fun h => iso_unreverse (S := reverse S) e (iso_map (unreverse S).inv e h)⟩

end GLCFoundations.Square
