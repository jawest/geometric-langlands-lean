import GLCSpanPathFiber

/-!
# Contracting the endpoint-path fiber of a split homotopy equivalence

A simplicial Mal'cev operation M(x,y,z) lets us correct a deformation
to fix the image pointwise. The two time variables in the contraction
of the fiber are the path parameter s and the deformation parameter t.
Their minimum shortens the projected path and their maximum keeps
the initial endpoint based.
-/
open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span.Under
open Corner Right
variable {n m l : ℕ} {t s : SimplexCategoryᵒᵖ}


open EndpointPath PathExtension CategoryTheory.Limits

structure Malcev (Y : SSet.{u}) where
  op : ∀ {t}, Y.obj t → Y.obj t → Y.obj t → Y.obj t
  natural : ∀ {s t} (θ : s ⟶ t) (x y z : Y.obj s),
    op (Y.map θ x) (Y.map θ y) (Y.map θ z) = Y.map θ (op x y z)
  left : ∀ {t} (x y : Y.obj t), op x x y = y
  right : ∀ {t} (x y : Y.obj t), op x y y = x

structure Split {X Y : SSet.{u}} (q : X ⟶ Y) where
  M : Malcev Y
  r : Y ⟶ X
  H : Y ⊗ I ⟶ Y
  retract : q ≫ r = 𝟙 _
  start : endpoint _ 0 ≫ H = r ≫ q
  finish : endpoint _ 1 ≫ H = 𝟙 _

namespace Split
variable {X Y : SSet.{u}} {q : X ⟶ Y} (R : Split q) (d : Y _⦋0⦌)
private theorem nat {X Y : SSet.{u}} (f : X ⟶ Y) (θ : t ⟶ s) (x : X.obj t) :
    f.app s (X.map θ x) = Y.map θ (f.app t x) := congrFun (f.naturality θ) x

abbrev proj := R.r ≫ q

theorem proj_image (x : X.obj t) : R.proj.app t (q.app t x) = q.app t x :=
  congrArg (q.app t) (congrFun (NatTrans.congr_app R.retract t) x)

def strong : Y ⊗ I ⟶ Y where
  app t a := R.M.op (R.H.app t a) (R.H.app t (R.proj.app t a.1,a.2)) (R.proj.app t a.1)
  naturality t s θ := by
    funext a
    change R.M.op (R.H.app s ((Y ⊗ I).map θ a))
      (R.H.app s (R.proj.app s (Y.map θ a.1),I.map θ a.2))
      (R.proj.app s (Y.map θ a.1)) = _
    rw [nat,nat]
    exact (congrArg (fun u => R.M.op (Y.map θ (R.H.app t a)) u (Y.map θ (R.proj.app t a.1))) (nat R.H θ (R.proj.app t a.1,a.2))).trans (R.M.natural θ _ _ _)

theorem strong_start (x : Y.obj t) : R.strong.app t (x,clock t 0) = R.proj.app t x := by
  have h (y) : R.H.app t (y,clock t 0) = R.proj.app t y :=
    congrFun (NatTrans.congr_app R.start t) y
  change R.M.op _ _ _ = _
  rw [h,h,show R.proj.app t (R.proj.app t x) = R.proj.app t x from R.proj_image _,R.M.left]

theorem strong_end (x : Y.obj t) : R.strong.app t (x,clock t 1) = x := by
  have h (y) : R.H.app t (y,clock t 1) = y := congrFun (NatTrans.congr_app R.finish t) y
  change R.M.op _ _ _ = _
  rw [h,h,R.M.right]

theorem strong_image (x : X.obj t) (b : I.{u}.obj t) :
    R.strong.app t (q.app t x,b) = q.app t x := by
  change R.M.op (R.H.app t (q.app t x,b)) (R.H.app t (R.proj.app t (q.app t x),b))
    (R.proj.app t (q.app t x)) = _
  rw [proj_image,R.M.left]

private def low (a b : I.{u}.obj t) : I.{u}.obj t :=
  SSet.stdSimplex.objMk ⟨fun i => min (a.down.toOrderHom i) (b.down.toOrderHom i),
    fun _ _ h => min_le_min (a.down.toOrderHom.monotone h) (b.down.toOrderHom.monotone h)⟩

private def high (a b : I.{u}.obj t) : I.{u}.obj t :=
  SSet.stdSimplex.objMk ⟨fun i => max (a.down.toOrderHom i) (b.down.toOrderHom i),
    fun _ _ h => max_le_max (a.down.toOrderHom.monotone h) (b.down.toOrderHom.monotone h)⟩

private theorem low_zero (a : I.{u}.obj t) : low a (clock t 0) = clock t 0 := by
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change (min (a.down.toOrderHom i) (0 : Fin 2)) = 0
  rw [min_eq_right (by simp)]
private theorem low_one (a : I.{u}.obj t) : low a (clock t 1) = a := by
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change (min (a.down.toOrderHom i) (1 : Fin 2)) = _
  exact min_eq_left (Fin.le_last (n := 1) _)
private theorem high_zero (a : I.{u}.obj t) : high a (clock t 0) = a := by
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change (max (a.down.toOrderHom i) (0 : Fin 2)) = _
  rw [max_eq_left (by simp)]
private theorem high_one (a : I.{u}.obj t) : high a (clock t 1) = clock t 1 := by
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change (max (a.down.toOrderHom i) (1 : Fin 2)) = _
  exact max_eq_right (Fin.le_last (n := 1) _)
private theorem low_swap (a b : I.{u}.obj t) : low a b = low b a := by
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact (min_comm (a.down.toOrderHom i) (b.down.toOrderHom i))
private theorem high_swap (a b : I.{u}.obj t) : high a b = high b a := by
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact (max_comm (a.down.toOrderHom i) (b.down.toOrderHom i))

abbrev atPath (q : X ⟶ Y) (d : Y _⦋0⦌) := run (pathMap q d)

private theorem p0 (x : (pathFiber q d).obj t) :
    (atPath q d).app t (x,clock t 0) = Y.map (collapse t.unop.len).op d := by
  have h : endpoint _ 0 ≫ atPath q d = fixed d _ := by
    rw [atPath,run_eval,pathMap,Category.assoc,forgetStart,equalizer.condition]
    rfl
  exact congrFun (NatTrans.congr_app h t) x

private theorem p1 (x : (pathFiber q d).obj t) :
    (atPath q d).app t (x,clock t 1) = q.app t ((baseMap q d).app t x) := by
  have h : endpoint _ 1 ≫ atPath q d = baseMap q d ≫ q := by
    rw [atPath,run_eval,pathMap,Category.assoc,baseMap,pullback.condition]
  exact congrFun (NatTrans.congr_app h t) x

private abbrev D (d : Y _⦋0⦌) (t : SimplexCategoryᵒᵖ) := Y.map (collapse t.unop.len).op d

def film : (pathFiber q d ⊗ I) ⊗ I ⟶ Y where
  app t a := R.M.op
    (R.M.op (R.strong.app t ((atPath q d).app t (a.1.1,a.2),a.1.2))
      (R.proj.app t ((atPath q d).app t (a.1.1,a.2)))
      (R.proj.app t ((atPath q d).app t (a.1.1,low a.2 a.1.2))))
    (R.strong.app t (D d t,high a.2 a.1.2)) (D d t)
  naturality t s θ := by
    funext a
    symm
    refine (R.M.natural θ _ _ _).symm.trans ?_
    rw [← R.M.natural,← nat R.strong,← nat R.strong,← nat R.proj,← nat R.proj]
    have h : Y.map θ (D d t) = D d s :=
      (FunctorToTypes.map_comp_apply Y (collapse t.unop.len).op θ d).symm
    change R.M.op (R.M.op (R.strong.app s (Y.map θ ((atPath q d).app t (a.1.1,a.2)),I.map θ a.1.2))
      (R.proj.app s (Y.map θ ((atPath q d).app t (a.1.1,a.2))))
      (R.proj.app s (Y.map θ ((atPath q d).app t (a.1.1,low a.2 a.1.2)))))
      (R.strong.app s (Y.map θ (D d t),I.map θ (high a.2 a.1.2))) (Y.map θ (D d t)) = _
    rw [h,← nat (atPath q d),← nat (atPath q d)]
    rfl

theorem film_start : endpoint _ 0 ≫ R.film d = fixed d _ := by
  apply NatTrans.ext
  funext t a
  change R.M.op (R.M.op (R.strong.app t ((atPath q d).app t (a.1,clock t 0),a.2))
      (R.proj.app t ((atPath q d).app t (a.1,clock t 0)))
      (R.proj.app t ((atPath q d).app t (a.1,low (clock t 0) a.2))))
    (R.strong.app t (D d t,high (clock t 0) a.2)) (D d t) = D d t
  rw [low_swap,high_swap,low_zero,high_zero,p0,R.M.right,R.M.left]

theorem film_end : endpoint _ 1 ≫ R.film d = (atPath q d ≫ R.r) ≫ q := by
  apply NatTrans.ext
  funext t a
  change R.M.op (R.M.op (R.strong.app t ((atPath q d).app t (a.1,clock t 1),a.2))
      (R.proj.app t ((atPath q d).app t (a.1,clock t 1)))
      (R.proj.app t ((atPath q d).app t (a.1,low (clock t 1) a.2))))
    (R.strong.app t (D d t,high (clock t 1) a.2)) (D d t) = _
  rw [low_swap,high_swap,low_one,high_one,p1,R.strong_image,R.proj_image,R.M.left,
    R.strong_end,R.M.right]
  rfl

def contract : pathFiber q d ⊗ I ⟶ pathFiber q d :=
  pairPath q d _ (R.film d) (R.film_start d) (R.film_end d)

theorem contract_end : endpoint _ 1 ≫ R.contract d = 𝟙 _ := by
  apply path_ext
  · rw [Category.assoc,contract,pairPath_base,Category.id_comp]
    apply NatTrans.ext
    funext t a
    exact (congrArg (R.r.app t) (p1 d a)).trans
      (congrFun (NatTrans.congr_app R.retract t) ((baseMap q d).app t a))
  rw [Category.assoc,contract,run_pre,pairPath_run,Category.id_comp]
  apply NatTrans.ext
  funext t a
  change R.M.op (R.M.op (R.strong.app t ((atPath q d).app t a,clock t 1))
      (R.proj.app t ((atPath q d).app t a))
      (R.proj.app t ((atPath q d).app t (a.1,low a.2 (clock t 1)))))
    (R.strong.app t (D d t,high a.2 (clock t 1))) (D d t) = _
  rw [low_one,high_one,R.strong_end,R.strong_end,R.M.right]
  exact R.M.right _ _

private def rootPath : (𝟙_ SSet.{u}) ⊗ I ⟶ Y where
  app t a := R.M.op (R.proj.app t (D d t)) (R.strong.app t (D d t,a.2)) (D d t)
  naturality t s θ := by
    funext a
    symm
    refine (R.M.natural θ _ _ _).symm.trans ?_
    rw [← nat R.proj,← nat R.strong]
    change R.M.op (R.proj.app s (Y.map θ (D d t))) (R.strong.app s
      (Y.map θ (D d t),I.map θ a.2)) (Y.map θ (D d t)) = _
    rw [show Y.map θ (D d t) = D d s from
      (FunctorToTypes.map_comp_apply Y (collapse t.unop.len).op θ d).symm]
    rfl

def center : 𝟙_ SSet.{u} ⟶ pathFiber q d :=
  pairPath q d (fixed d _ ≫ R.r) (R.rootPath d)
    (by
      apply NatTrans.ext
      funext t a
      exact (congrArg (fun y => R.M.op (R.proj.app t (D d t)) y (D d t))
        (R.strong_start (D d t))).trans (R.M.left _ _))
    (by
      apply NatTrans.ext
      funext t a
      exact (congrArg (fun y => R.M.op (R.proj.app t (D d t)) y (D d t))
        (R.strong_end (D d t))).trans (R.M.right _ _))

theorem contract_start : endpoint _ 0 ≫ R.contract d =
    ChosenFiniteProducts.toUnit _ ≫ R.center d := by
  apply path_ext
  · rw [Category.assoc,contract,pairPath_base,center,Category.assoc,pairPath_base]
    apply NatTrans.ext
    funext t a
    exact congrArg (R.r.app t) (p0 d a)
  rw [Category.assoc,contract,run_pre,pairPath_run,Category.assoc,center,run_pre,pairPath_run]
  apply NatTrans.ext
  funext t a
  change R.M.op (R.M.op (R.strong.app t ((atPath q d).app t a,clock t 0))
      (R.proj.app t ((atPath q d).app t a))
      (R.proj.app t ((atPath q d).app t (a.1,low a.2 (clock t 0)))))
    (R.strong.app t (D d t,high a.2 (clock t 0))) (D d t) = _
  rw [low_zero,high_zero,R.strong_start,R.M.left,p0]
  rfl

end Split
end GLCFoundations.CoherentNerve.Span.Under
