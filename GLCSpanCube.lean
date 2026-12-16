import GLCSpanScene

/-! # Glue the two mixed corners over the whole parameter cube -/
open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span.Under
open Corner Right
variable {n m l : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  {F G Z P T : C} {f : F ⟶ G} {g : F ⟶ Z}

theorem unique_path (a : (leg (first.{u} 0)).obj t) : a = direct t := by
  apply flags_ext
  intro r
  ext x
  obtain ⟨x⟩ := x
  refine iff_of_true ?_ (Set.mem_univ _)
  fin_cases x
  · exact (a.obj r).left
  exact (a.obj r).right

abbrev collapse (n : ℕ) := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0

theorem Scene.wing_empty (w : Scene f T n) (D : Side f T 0)
    (h : (SimplicialNerve C).map (shift (shift (tip n))).op w.val = D.val) :
    w.wing (empty n (op ⦋m⦌)) = D.pull (turn (collapse m)) := by
  apply side_ext
  · intro i
    rw [arm_pull,wing,Recipe.arm_build]
    apply NatTrans.ext
    funext t p
    change w.readAt (d := 1) w.mid_eq (empty n t) (clock t 0) =
      (arm D (first 0)).app t ((induced (collapse m)).app t p)
    rw [unique_path ((induced (collapse m)).app t p),readAt,mixed_empty]
    exact same_val (x := mid 0) (y := tag (first 0)) h w.mid_eq w.back
      (at_mid D) (at_tag D _) (route (i := first 0) 1 (direct t) (clock t 0))
  intro i
  rw [track_pull,wing,Recipe.track_build]
  apply NatTrans.ext
  funext t p
  change w.readAt (d := 0) w.src_eq (empty n t) p.2 =
    (track D (first 0)).app t ((induced (collapse m)).app t p.1,p.2)
  rw [unique_path ((induced (collapse m)).app t p.1),readAt,mixed_empty]
  exact same_val (x := src 0) (y := tag (first 0)) h w.src_eq w.back
    (at_src D) (at_tag D _) (route (i := first 0) 0 (direct t) p.2)

private def sharedPath (a : (Box.{u} n).obj t) :
    (paths (first (n+2)) (last (n+2))).obj t where
  obj r := {
    I := {p | first (n+2) = p ∨ (∃ y ∈ a r, bump (old y) = p) ∨ last (n+2) = p}
    left := .inl rfl
    right := .inr (.inr rfl)
    left_le := fun x _ => Fin.zero_le x.down
    le_right := fun x _ => Fin.le_last x.down }
  map f := ⟨⟨by
    rintro _ (h|⟨y,hy,rfl⟩|h)
    · exact .inl h
    · exact .inr (.inl ⟨y,a.monotone (leOfHom f) hy,rfl⟩)
    exact .inr (.inr h)⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem mixed_start (a : (Box.{u} n).obj t) :
    mixed 0 a (clock t 0) =
      ((SimplicialThickening.functor (act (seam (n+1)))).map
        (pt (first (n+2))) (pt (last (n+2)))).app t (sharedPath a) := by
  apply flags_ext
  intro r
  ext p
  rw [mixed_mem]
  change _ ↔ p ∈ act (seam (n+1)) '' ((sharedPath a).obj r).I
  constructor
  · rintro (rfl|⟨e,rfl⟩|⟨y,h,rfl⟩|rfl)
    · exact ⟨_,.inl rfl,rfl⟩
    · exact ((show (0 : Fin 2) ≠ 1 by decide) e).elim
    · exact ⟨_,.inr (.inl ⟨y,h,rfl⟩),rfl⟩
    exact ⟨_,.inr (.inr rfl),rfl⟩
  rintro ⟨_,rfl|⟨y,h,rfl⟩|rfl,rfl⟩
  · exact .inl rfl
  · exact .inr (.inr (.inl ⟨y,h,rfl⟩))
  exact .inr (.inr (.inr rfl))

variable {c : Data f g P 0} {d : Data f g T 0} (x : (maps c d) _⦋n⦌)

abbrev arrow := (project c d).app (op ⦋n⦌) x

def west : Scene f T n := ⟨x.val.left,x.val.front,obj_end (arrow x)⟩

theorem east_tail : (SimplicialNerve C).map (tailBlock (n+1)).op x.val.right =
    (arrow x).val := (same_tail x.val).symm

def east : Scene g T n := ⟨x.val.right,x.val.other,
  (congrArg (fun z => z.obj (pt (endPt n))) (east_tail x)).trans (obj_end (arrow x))⟩

def square (a : (Box.{u} n) _⦋m⦌) : Data f g T m where
      left := (west x).wing a
      right := (east x).wing a
      shared := by
        apply seam_eq
        intro i s p
        rw [Scene.wing,Scene.wing,Recipe.track_build,Recipe.track_build]
        let q := (Box n).map (cut p).op a
        change (west x).readAt (d := 0) (west x).src_eq q (clock s 0) =
          (east x).readAt (d := 0) (east x).src_eq q (clock s 0)
        rw [Scene.readAt, Scene.readAt, mixed_start]
        exact same_val (x := first (n+2)) (y := last (n+2)) x.val.shared
          (west x).src_eq (west x).back (east x).src_eq (east x).back (sharedPath q)

theorem square_pull (a : (Box.{u} n) _⦋m⦌) (θ : ⦋l⦌ ⟶ ⦋m⦌) :
    square x ((Box n).map θ.op a) = (square x a).pull (turn θ) :=
  Pair.ext ((west x).wing_pull a θ) ((east x).wing_pull a θ)

theorem square_image (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : (Box.{u} m) _⦋l⦌) :
    square ((maps c d).map θ.op x) a = square x ((image θ).app _ a) :=
  Pair.ext ((west x).wing_image _ θ rfl a) ((east x).wing_image _ θ rfl a)

theorem square_empty : square x (empty n (op ⦋m⦌)) = d.pull (turn (collapse m)) :=
  Pair.ext ((west x).wing_empty d.left (congrArg Joined.left x.property.2))
    ((east x).wing_empty d.right (congrArg Joined.right x.property.2))

end GLCFoundations.CoherentNerve.Span.Under
