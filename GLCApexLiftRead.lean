import GLCApexLiftPaths

/-! # Read the value of a reflected mixed path in the enriched Hom -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Transport
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule

variable {k : Type u} [Field k] (T X : Ch k) {m n p q : ℕ} {t s : SimplexCategoryᵒᵖ}
open Cocones.Assembly PathExtension EndpointPath
variable {i : V.{u} p} {j : V.{u} n} (b : (cross i j).obj t)
variable (z : (LMap T X) _⦋n⦌)
abbrev arrowAt := z.val.val
theorem fin_obj (j : V.{u} n) : obj (arrowAt T X z) (act (skip n) j) = T :=
  congrArg (fun d : (ambient k) _⦋n⦌ => d.obj (pt j)) z.property

theorem move_op {A B C D : Ch k} (e : A = B) (f : C = D) (w : (sHom A C).obj t) :
    Right.move (congrArg op f) (congrArg op e) w = Right.move e f w := by
  subst B D
  rfl

theorem read_mirror {v w v' w' : V.{u} (n+1)}
    (e : v = v') (f : w = w')
    (l : obj (arrowAt T X z) v = model X) (r : obj (arrowAt T X z) w = T)
    (l' : obj (arrowAt T X z) v' = model X) (r' : obj (arrowAt T X z) w' = T)
    (a : (paths v w).obj t) (a' : (paths v' w').obj t)
    (g : ∀ j, (a.obj j).I = (a'.obj j).I) :
    Right.move l r (((arrowAt T X z).map _ _).app t a) =
      Right.move (congrArg op r') (congrArg op l') (((arrowAt T X z).map _ _).app t a') := by
  subst v' w'
  rw [move_op,flags_ext g]

theorem read_flag :
    Right.move (first_obj X z.val) (fin_obj T X z j)
      (((arrowAt T X z).map _ _).app t (through b)) =
       ((flagAt T X z).down.maps (Span.flip j)).app t (reflected b) := by
  have l : Corner.first (n+1) = Span.flip (endPt.{u} n) :=
    (Reflection.twice (Corner.first _)).symm.trans (congrArg Span.flip (flip_start n))
  have r : act (skip n) j = Span.flip (old (Span.flip j)) :=
    (Reflection.twice _).symm.trans (congrArg Span.flip (flip_skip j))
  refine read_mirror T X z l r _ _ (l ▸ first_obj X z.val) (r ▸ fin_obj T X z j)
    (through b) (Reflection.mirror (reflected b)) ?_
  intro u
  change _ = Span.flip '' ((reflected b).obj u).I
  rw [reflected_set,Set.image_image]
  simp only [Reflection.twice,Set.image_id']

theorem read_encode (x : (BK.whole T X) _⦋n⦌) :
    ((flagAt T X ((encode T X).app _ (ULift.up x))).down.maps (Span.flip j)).app t (reflected b) =
      ((undo (H T X)).app t).hom ((BK.whole T X).map (time b).down.op x) := by
  rw [encode_read]
  change (BK.whole T X).map (cut (reflected b)).op _ = _
  rw [cut_reflected]
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((undo (H T X)).naturality (time b).down.op)) x).symm

end GLCFoundations.FieldStages.Weights.Transport
