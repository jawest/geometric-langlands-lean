import GLCApexLiftRead

/-! # The outgoing face of the slice section agrees with the strict family -/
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
variable (z : (LMap T X) _⦋n⦌) (d : StringOf X p)

def family : LMap T X ⟶ fiber T X where
  app t z := ⟨(Cylinder.out (root X)).app t ((extendSlice X).app t z.val),z.property⟩
  naturality := by
    intro t s φ
    funext z
    exact Subtype.ext (congrFun ((extendSlice X ≫ Cylinder.out (root X)).naturality φ) z.val)

theorem peel {v w v' w' : V.{u} (n+1+p+1)}
    (a : (ambient k).obj (op (block p (n+1)))) (e : v = v') (f : w = w')
    (l : a.obj (pt v) = stage X d i) (r : a.obj (pt w) = T)
    (l' : a.obj (pt v') = stage X d i) (r' : a.obj (pt w') = T)
    (a₀ : (paths v w).obj t) (a₁ : (paths v' w').obj t)
    (g : ∀ j, (a₀.obj j).I = (a₁.obj j).I) :
    Right.move l r ((a.map _ _).app t a₀) = Right.move l' r' ((a.map _ _).app t a₁) := by
  subst v' w'
  rw [flags_ext g]

theorem move_tail {B C D : Ch k} (f : C = T) (g : D = C)
    (e : B = model X) (x : (sHom (stage X d i) (model X)).obj t)
    (y : (sHom B C).obj t) :
    Right.move (labL X d (arrowAt T X z) i) (g.trans f)
      (Right.move (labL X d (arrowAt T X z) i).symm g.symm
        ((sHomComp _ _ _).app t (x,Right.move e rfl y))) =
      (sHomComp (stage X d i) (model X) T).app t (x,Right.move e f y) := by
  subst C D
  exact cancel_move _ _ _

theorem family_read :
    Sweep.read T X ((family T X).app _ z) d b =
      (sHomComp (stage X d i) (model X) T).app t
        ((mappingUnitEquiv k _ _ (Mapping.inc X (atStage X d i))).app t PUnit.unit,
          ((flagAt T X z).down.maps (Span.flip j)).app t (reflected b)) := by
  let a := arrowAt T X z
  let u := realize X d a (first_obj X z.val)
  let g := act (both (𝟙 ⦋p⦌) (skip n))
  refine (peel T X d (i := i) u (moveL (𝟙 _) (skip n) i) (moveR (𝟙 _) (skip n) j)
    (Sweep.src T X ((family T X).app _ z) d i) (Sweep.dst T X ((family T X).app _ z) d j)
    (labL X d a i) ((labR X d a _).trans (fin_obj T X z j))
    (((SimplicialThickening.functor g).map _ _).app t b) (raisePath b) (fun r =>
      (push_set _ _ _ b r).symm)).trans ?_
  unfold u
  change Right.move _ _ ((grid X d a (first_obj X z.val) _ _).app t (raisePath b)) = _
  rw [gridCross,← read_flag]
  exact move_tail T X z d (fin_obj T X z j) (labR X d a _) (first_obj X z.val)
    ((mappingUnitEquiv k _ _ (Mapping.inc X (atStage X d i))).app t PUnit.unit)
      ((a.map _ _).app t (through b))


theorem strict_app (x : (BK.whole T X) _⦋n⦌) :
    (family T X).app (op ⦋n⦌) ((encode T X).app _ (ULift.up x)) = Sweep.send T X x := by
  apply Sweep.ext
  intro p d i j s b
  rw [family_read,read_encode,Sweep.send_read]

theorem strict_eval : encode T X ≫ family T X = strictFamily T X := by
  apply NatTrans.ext
  funext t z
  exact strict_app T X (n := t.unop.len) z.down

end GLCFoundations.FieldStages.Weights.Transport
