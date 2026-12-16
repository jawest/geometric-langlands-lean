import GLCSpanPanel

/-! # Joint detection of morphisms by the tail and four maps on the cube -/
open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span.Under
open Corner Right
variable {n m l : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  {F G Z P T : C} {f : F ⟶ G} {g : F ⟶ Z}

open EndpointPath
variable {i : V.{u} n} {a : (Box.{u} n).obj t}

abbrev upTail (p : (leg i).obj t) :=
  ((SimplicialThickening.functor (act (tailBlock (n+1)))).map
    (pt (old i)) (pt (endPt n))).app t p

theorem strip_mem (p : (leg i).obj t) (r : Fin (t.unop.len+1)) (j : V.{u} n) :
    j ∈ strip (n := n) (upTail p) r ↔ old j ∈ (p.obj r).I := by
  change node j ∈ act (tailBlock (n+1)) '' (p.obj r).I ↔ _
  refine ⟨?_,fun h => ⟨_,h,rfl⟩⟩
  rintro ⟨⟨x⟩,h,e⟩
  obtain rfl : x = j.down.castSucc :=
    Fin.succ_injective _ (Fin.succ_injective _ (congrArg ULift.down e))
  exact h

theorem through_tail (p : (leg i).obj t) : Through (strip (n := n) (upTail p)) i :=
  fun r => (strip_mem p r i).mpr (p.obj r).left

theorem suffix_tail (p : (leg i).obj t) : suffix (through_tail p) = p := by
  apply flags_ext
  intro r
  ext x
  constructor
  · rintro (⟨y,h,_,rfl⟩|rfl)
    · exact (strip_mem p r y).mp h
    exact (p.obj r).right
  intro h
  obtain ⟨y,rfl⟩|rfl := casesPt x
  · exact .inl ⟨y,(strip_mem p r y).mpr h,(p.obj r).left_le _ h,rfl⟩
  exact .inr rfl

theorem tail_surj (p : (paths (node i) (endTag n)).obj t) :
    ∃ b : (leg i).obj t, upTail b = p := by
  have h : Through (strip p) i := fun r => (p.obj r).left
  refine ⟨suffix h,?_⟩
  apply flags_ext
  intro r
  ext x
  change x ∈ act (tailBlock (n+1)) '' ((suffix h).obj r).I ↔ _
  constructor
  · rintro ⟨_,⟨j,hj,_,rfl⟩|rfl,rfl⟩
    · exact hj
    exact (p.obj r).right
  intro e
  rcases split4 x with rfl|rfl|⟨j,rfl⟩|rfl
  · exact (not_le_of_gt ((src_mid _).trans (mid_node i)) ((p.obj r).left_le _ e)).elim
  · exact (not_le_of_gt (mid_node i) ((p.obj r).left_le _ e)).elim
  · exact ⟨_,.inl ⟨j,e,node_le.mp ((p.obj r).left_le _ e),rfl⟩,rfl⟩
  exact ⟨_,.inr rfl,rfl⟩

namespace Scene
variable (w : Scene f T n)

def side : Box.{u} n ⟶ sHom G T where
  app t a := w.readAt (d := 1) w.mid_eq a (clock t 0)
  naturality _ _ θ := by funext a; exact w.read_map (d := 1) w.mid_eq a (clock _ 0) θ

def film : Box.{u} n ⊗ I ⟶ sHom F T where
  app _ a := w.readAt (d := 0) w.src_eq a.1 a.2
  naturality _ _ θ := by funext a; exact w.read_map (d := 0) w.src_eq a.1 a.2 θ

theorem side_stairs (a : (Box.{u} n) _⦋m⦌) :
    (arm (w.wing a) (first m)).app _ (stairs m) = w.side.app _ a := by
  rw [wing,Recipe.arm_build]
  change w.side.app _ ((Box n).map (cut (stairs.{u} m)).op a) = _
  rw [cut_stairs,op_id,FunctorToTypes.map_id_apply]

theorem film_stairs (a : (Box.{u} n) _⦋m⦌) (b : I.{u} _⦋m⦌) :
    (track (w.wing a) (first m)).app _ (stairs m,b) = w.film.app _ (a,b) := by
  rw [wing,Recipe.track_build]
  change w.film.app _ ((Box n).map (cut (stairs.{u} m)).op a,b) = _
  rw [cut_stairs,op_id,FunctorToTypes.map_id_apply]

theorem side_empty (D : Side f T 0)
    (h : (SimplicialNerve C).map (shift (shift (tip n))).op w.val = D.val) :
    w.side.app t (empty n t) = (arm D (first 0)).app t (direct t) := by
  erw [← side_stairs (m := t.unop.len),wing_empty w D h,arm_pull]
  let a := (induced (collapse t.unop.len)).app t (stairs t.unop.len)
  change (arm D (first 0)).app t a = _
  rw [unique_path a]

theorem film_empty (D : Side f T 0)
    (h : (SimplicialNerve C).map (shift (shift (tip n))).op w.val = D.val) (b : I.{u}.obj t) :
    w.film.app t (empty n t,b) = (track D (first 0)).app t (direct t,b) := by
  erw [← film_stairs (m := t.unop.len),wing_empty w D h,track_pull]
  let a := (induced (collapse t.unop.len)).app t (stairs t.unop.len)
  change (track D (first 0)).app t (a,b) = _
  rw [unique_path a]

theorem side_reindex (w' : Scene f T m) (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (e : w'.val = (SimplicialNerve C).map (shift (shift (Right.extend θ))).op w.val) :
    w'.side = image θ ≫ w.side := by
  apply NatTrans.ext
  funext t a
  exact (w'.side_stairs (m := t.unop.len) a).symm.trans
    ((congrArg (fun z => (arm z (first t.unop.len)).app t (stairs _))
      (w.wing_image (l := t.unop.len) w' θ e a)).trans (w.side_stairs (m := t.unop.len) _))

theorem film_reindex (w' : Scene f T m) (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (e : w'.val = (SimplicialNerve C).map (shift (shift (Right.extend θ))).op w.val) :
    w'.film = (image θ ▷ I) ≫ w.film := by
  apply NatTrans.ext
  funext t a
  exact (w'.film_stairs (m := t.unop.len) a.1 a.2).symm.trans
    ((congrArg (fun z => (track z (first t.unop.len)).app t (stairs _,a.2))
      (w.wing_image (l := t.unop.len) w' θ e a.1)).trans (w.film_stairs (m := t.unop.len) _ _))

theorem detect (w' : Scene f T n)
    (h : (SimplicialNerve C).map (shift (shift (initial n))).op w.val =
      (SimplicialNerve C).map (shift (shift (initial n))).op w'.val)
    (e : (SimplicialNerve C).map (tailBlock (n+1)).op w.val =
      (SimplicialNerve C).map (tailBlock (n+1)).op w'.val)
    (s : w.side = w'.side) (r : w.film = w'.film) : w.val = w'.val := by
  rw [old_shift] at h
  refine Apex.ext_last h (w.back.trans w'.back.symm) ?_
  intro i t p b
  obtain rfl|rfl|⟨i,rfl⟩ := split3 i
  · apply align _ _ w.src_eq w.back w'.src_eq w'.back
    erw [← mixed_long (n := n) p]
    exact congrFun (NatTrans.congr_app r t) (strip p,bit p)
  · apply align _ _ w.mid_eq w.back w'.mid_eq w'.back
    erw [← mixed_short (n := n) p]
    exact congrFun (NatTrans.congr_app s t) (strip p)
  obtain ⟨a,rfl⟩ := tail_surj (i := i) p
  exact same_val (x := old i) (y := endPt n) e b (w.back.trans w'.back.symm) rfl rfl a

end Scene
end GLCFoundations.CoherentNerve.Span.Under
