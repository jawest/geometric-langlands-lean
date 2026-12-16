import GLCSpanMixed

/-! # Reading a cube of actual joined cocones from a morphism -/
open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span.Under
open Corner Right
variable {n m l : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  {F G Z P T : C} {f : F ⟶ G} {g : F ⟶ Z}

structure Scene (f : F ⟶ G) (T : C) (n : ℕ) where
  val : (SimplicialNerve C) _⦋n+3⦌
  front : (SimplicialNerve C).map (base (n+1)).op val = edge f
  back : val.obj (pt (endTag n)) = T

namespace Scene
variable (w : Scene f T n)
theorem src_eq : w.val.obj (pt (src (n+1))) = F :=
  congrArg (fun z => z.obj (edgePoint 0)) w.front
theorem mid_eq : w.val.obj (pt (mid (n+1))) = G :=
  congrArg (fun z => z.obj (edgePoint 1)) w.front

def readAt {X : C} {d : Fin 2} (e : w.val.obj (pt (pos (n+1) d)) = X)
    (a : (Box.{u} n).obj t) (b : (Δ[1] : SSet.{u}).obj t) : (sHom X T).obj t :=
  move e w.back ((w.val.map (pt (pos (n+1) d)) (pt (endTag n))).app t (mixed d a b))

theorem read_map {X : C} {d : Fin 2} (e : w.val.obj (pt (pos (n+1) d)) = X)
    (a : (Box.{u} n).obj t) (b : (Δ[1] : SSet.{u}).obj t) (θ : t ⟶ s) :
    w.readAt e ((Box n).map θ a) (Δ[1].map θ b) = (sHom X T).map θ (w.readAt e a b) := by
  have h : mixed d ((Box n).map θ a) (Δ[1].map θ b) =
      (paths (pos (n+1) d) (endTag n)).map θ (mixed d a b) := flags_ext (fun _ => rfl)
  unfold readAt
  rw [h]
  exact (congrArg (move e w.back) (congrFun
    ((w.val.map (pt (pos (n+1) d)) (pt (endTag n))).naturality θ) (mixed d a b))).trans
      (move_map _ _ _ θ)

private theorem mixed_end (a : (Box.{u} n).obj t) :
    mixed 0 a (clock t 1) = Right.join (stem (n+1) t) (mixed 1 a (clock t 0)) := by
  apply flags_ext
  intro r
  ext x
  rw [mixed_mem]
  change _ ↔ (∃ y : V.{u} 1, y ∈ Set.univ ∧ act (base (n+1)) y = x) ∨
    x ∈ ((mixed 1 a (clock t 0)).obj r).I
  rw [mixed_mem]
  constructor
  · rintro (rfl|⟨_,rfl⟩|h)
    · exact .inl ⟨first 1,Set.mem_univ _,rfl⟩
    · exact .inr (.inl rfl)
    exact .inr (.inr (.inr h))
  rintro (⟨⟨y⟩,_,rfl⟩|rfl|⟨_,rfl⟩|h)
  · fin_cases y
    · exact .inl rfl
    exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inr (.inl ⟨rfl,rfl⟩)
  exact .inr (.inr h)

theorem finish (a : (Box.{u} n).obj t) :
    w.readAt (d := 0) w.src_eq a (clock t 1) =
      (sHomComp F G T).app t ((eHomEquiv SSet f).app t PUnit.unit,
        w.readAt (d := 1) w.mid_eq a (clock t 0)) := by
  have h := congrFun (NatTrans.congr_app (w.val.map_comp (pt (src (n+1)))
    (pt (mid (n+1))) (pt (endTag n))) t) (stem (n+1) t,mixed 1 a (clock t 0))
  change (w.val.map _ _).app t (Right.join (stem (n+1) t) (mixed 1 a (clock t 0))) =
    (sHomComp _ _ _).app t ((w.val.map _ _).app t (stem (n+1) t),
      (w.val.map _ _).app t (mixed 1 a (clock t 0))) at h
  have e : move w.src_eq w.mid_eq ((w.val.map _ _).app t (stem (n+1) t)) =
      (eHomEquiv SSet f).app t PUnit.unit :=
    same_val (x := first 1) (y := last 1) w.front w.src_eq w.mid_eq rfl rfl (direct t)
  erw [readAt, mixed_end, h, move_comp _ w.mid_eq, e]
  rfl

def recipe (a : (Box.{u} n) _⦋m⦌) : Recipe f T m where
  legMap := {
    maps := fun i => {
      app := fun t p => w.readAt (d := 1) w.mid_eq ((Box n).map (cut (i := i) p).op a) (clock t 0)
      naturality := by
        intro t s θ
        funext p
        exact w.read_map (d := 1) w.mid_eq ((Box n).map (cut p).op a) (clock t 0) θ }
    prepend := by
      intro i j t p b
      dsimp only
      rw [cut_join] }
  path i := {
    app := fun _ p => w.readAt (d := 0) w.src_eq ((Box n).map (cut (i := i) p.1).op a) p.2
    naturality := by
      intro t s θ
      funext p
      exact w.read_map (d := 0) w.src_eq ((Box n).map (cut p.1).op a) p.2 θ }
  compat := by
    intro i j t p b r
    dsimp only
    rw [cut_join]
  finish _ _ _ := w.finish _

def wing (a : (Box.{u} n) _⦋m⦌) := (w.recipe a).build

theorem wing_pull (a : (Box.{u} n) _⦋m⦌) (θ : ⦋l⦌ ⟶ ⦋m⦌) :
    w.wing ((Box n).map θ.op a) = (w.wing a).pull (turn θ) := by
  apply side_ext
  · intro i
    rw [arm_pull,wing,wing,Recipe.arm_build,Recipe.arm_build]
    apply NatTrans.ext
    funext t p
    change _ = w.readAt (d := 1) w.mid_eq
      ((Box n).map (cut ((induced θ).app t p)).op a) (clock t 0)
    rw [cut_push]
    rfl
  intro i
  rw [track_pull,wing,wing,Recipe.track_build,Recipe.track_build]
  apply NatTrans.ext
  funext t p
  change _ = w.readAt (d := 0) w.src_eq ((Box n).map (cut ((induced θ).app t p.1)).op a) p.2
  rw [cut_push]
  rfl

private theorem transport {X Y : C} {p q : V.{u} (m+3)} {p' q' : V.{u} (n+3)}
    (θ : ⦋m⦌ ⟶ ⦋n⦌) (hp : raise θ p = p') (hq : raise θ q = q')
    (e : w.val.obj (pt (raise θ p)) = X) (e' : w.val.obj (pt (raise θ q)) = Y)
    (h : w.val.obj (pt p') = X) (h' : w.val.obj (pt q') = Y) (a : (paths p q).obj t) :
    move e e' ((w.val.map _ _).app t
      (((SimplicialThickening.functor (raise θ)).map (pt p) (pt q)).app t a)) =
      move h h' ((w.val.map _ _).app t ((push (raise θ) hp hq).app t a)) := by
  subst p' q'
  rfl

theorem wing_image (w' : Scene f T m) (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (e : w'.val = (SimplicialNerve C).map (shift (shift (Right.extend θ))).op w.val)
    (a : (Box.{u} m) _⦋l⦌) : w'.wing a = w.wing ((image θ).app _ a) := by
  have aux {X : C} {d : Fin 2} (e' : w'.val.obj (pt (pos (m+1) d)) = X)
      (h : w.val.obj (pt (pos (n+1) d)) = X) {s : SimplexCategoryᵒᵖ}
      (p : (Box.{u} m).obj s) (b : (Δ[1] : SSet.{u}).obj s) :
      w'.readAt e' p b = w.readAt h ((image θ).app _ p) b := by
    have hx := (congrArg (fun z => z.obj (pt (pos (m+1) d))) e).symm.trans e'
    have hy := (congrArg (fun z => z.obj (pt (endTag m))) e).symm.trans w'.back
    refine (same_val (x := pos (m+1) d) (y := endTag m) e e' w'.back hx hy (mixed d p b)).trans ?_
    refine (w.transport θ (raise_pos θ d) (raise_end θ) hx hy h w.back (mixed d p b)).trans ?_
    rw [mixed_natural]
    rfl
  apply side_ext
  · intro i
    rw [wing,wing,Recipe.arm_build,Recipe.arm_build]
    apply NatTrans.ext
    funext s p
    exact aux (d := 1) w'.mid_eq w.mid_eq ((Box m).map (cut p).op a) (clock s 0)
  intro i
  rw [wing,wing,Recipe.track_build,Recipe.track_build]
  apply NatTrans.ext
  funext s p
  exact aux (d := 0) w'.src_eq w.src_eq ((Box m).map (cut p.1).op a) p.2

end Scene
end GLCFoundations.CoherentNerve.Span.Under
