import GLCSpanSplit

/-! # On the punctured cube the mixed corner is actual postcomposition -/
open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span.Under
open Corner Right
variable {n m l : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  {F G Z P T : C} {f : F ⟶ G} {g : F ⟶ Z}

variable {i : V.{u} n} {a : (Box.{u} n).obj t}
theorem Scene.factor (w : Scene f T n) (D : Side f P 0) (z : (Right.hom P T) _⦋n⦌)
    (hc : (SimplicialNerve C).map (shift (shift (initial n))).op w.val =
      (SimplicialNerve C).map (shift (shift (collapse n))).op D.val)
    (ht : (SimplicialNerve C).map (tailBlock (n+1)).op w.val = z.val)
    (h : Through a i) (b : (Δ[1] : SSet.{u}).obj t)
    {X : C} {d : Fin 2} (e : w.val.obj (pt (pos (n+1) d)) = X)
    (e' : D.val.obj (pt (pos 0 d)) = X) :
    w.readAt e a b = (sHomComp X P T).app t
      (value D e' (i := first 0) (direct t) b, ((Right.read z).maps i).app t (suffix h)) := by
  have hi : w.val.obj (pt (node i)) = P :=
    (congrArg (fun y => y.obj (pt (old i))) ht).trans (obj_old z i)
  let r : (paths (node i) (endTag n)).obj t := ((SimplicialThickening.functor (act (tailBlock (n+1)))).map
    (pt (old i)) (pt (endPt n))).app t (suffix h)
  have hr : move hi w.back ((w.val.map _ _).app t r) =
      ((Right.read z).maps i).app t (suffix h) :=
    same_val (x := old i) (y := endPt n) ht hi w.back (obj_old z i) (obj_end z) (suffix h)
  let l := (push (act (shift (shift (initial n))))
    (show act (shift (shift (initial n))) (pos n d) = pos (n+1) d by fin_cases d <;> rfl)
    (show act (shift (shift (initial n))) (liftPt i) = node i by rfl)).app t (lead h d b)
  have hl : move e hi ((w.val.map _ _).app t l) = value D e' (i := first 0) (direct t) b := by
    rw [value, ← lead_collapse h d b]
    fin_cases d
    · exact same_val (x := pos n 0) (y := liftPt i) hc e hi e' (at_tag D (first 0)) (lead h 0 b)
    exact same_val (x := pos n 1) (y := liftPt i) hc e hi e' (at_tag D (first 0)) (lead h 1 b)
  have q := congrFun (NatTrans.congr_app (w.val.map_comp (pt (pos (n+1) d))
    (pt (node i)) (pt (endTag n))) t) (l,r)
  change (w.val.map _ _).app t (Right.join l r) =
    (sHomComp _ _ _).app t ((w.val.map _ _).app t l,(w.val.map _ _).app t r) at q
  erw [readAt,mixed_split h, q, move_comp _ hi,hl,hr]

variable {c : Data f g P 0} {d : Data f g T 0} (x : (maps c d) _⦋n⦌)

theorem square_post (h : Through a i) {j : V.{u} t.unop.len} (p : (leg j).obj s)
    (b : (Δ[1] : SSet.{u}).obj s) :
    let y := (sHom P T).map (cut p).op (((Right.read (arrow x)).maps i).app t (suffix h))
    let w := square (m := t.unop.len) x a
    (arm w.left j).app s p =
      (sHomComp G P T).app s ((arm c.left (first 0)).app s (direct s),y) ∧
    (track w.left j).app s (p,b) =
      (sHomComp F P T).app s ((track c.left (first 0)).app s (direct s,b),y) ∧
    (arm w.right j).app s p =
      (sHomComp Z P T).app s ((arm c.right (first 0)).app s (direct s),y) ∧
    (track w.right j).app s (p,b) =
      (sHomComp F P T).app s ((track c.right (first 0)).app s (direct s,b),y) := by
  intro y w
  have he : Through ((Box n).map (cut p).op a) i := fun r => h _
  have hy : y = ((Right.read (arrow x)).maps i).app s (suffix he) := by
    refine (congrFun (((Right.read (arrow x)).maps i).naturality (cut p).op) (suffix h)).symm.trans ?_
    apply congrArg (((Right.read (arrow x)).maps i).app s)
    exact flags_ext (fun _ => rfl)
  rw [hy]
  have hw := congrArg Joined.left x.property.1
  have hk := congrArg Joined.right x.property.1
  dsimp only [w,square,Scene.wing]
  rw [Recipe.arm_build,Recipe.track_build,Recipe.arm_build,Recipe.track_build]
  exact ⟨(west x).factor c.left (arrow x) hw rfl he (clock s 0) (d := 1) (west x).mid_eq (at_mid _),
    (west x).factor c.left (arrow x) hw rfl he b (d := 0) (west x).src_eq (at_src _),
    (east x).factor c.right (arrow x) hk (east_tail x) he (clock s 0) (d := 1) (east x).mid_eq (at_mid _),
    (east x).factor c.right (arrow x) hk (east_tail x) he b (d := 0) (east x).src_eq (at_src _)⟩

end GLCFoundations.CoherentNerve.Span.Under
