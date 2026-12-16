import GLCSpanCoordinates

/-! # Reconstruction and detection in the actual undercategory right mapping space -/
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

structure Chart (c : Data f g P 0) (d : Data f g T 0) (n : ℕ) where
  A : Box.{u} n ⟶ sHom P T
  coherent : Coherent A
  L : Panel c.left A
  R : Panel c.right A
  middle : ∀ t a, L.movie.app t (a,clock t 0) = R.movie.app t (a,clock t 0)
  leftSide : ∀ t, L.armMap.app t (empty n t) = (arm d.left (first 0)).app t (direct t)
  rightSide : ∀ t, R.armMap.app t (empty n t) = (arm d.right (first 0)).app t (direct t)
  leftFilm : ∀ t b, L.movie.app t (empty n t,b) = (track d.left (first 0)).app t (direct t,b)
  rightFilm : ∀ t b, R.movie.app t (empty n t,b) = (track d.right (first 0)).app t (direct t,b)

variable {c : Data f g P 0} {d : Data f g T 0}

def Chart.build (b : Chart c d n) : (maps c d) _⦋n⦌ :=
  ⟨⟨(b.L.apex b.coherent).build,(b.R.apex b.coherent).build,
    (b.L.scene b.coherent).front,(b.R.scene b.coherent).front,
    b.L.shared b.coherent b.R c.shared b.middle⟩,
    Joined.ext (b.L.initial_face b.coherent) (b.R.initial_face b.coherent),
    Joined.ext (b.L.tip_face b.coherent d.left b.leftSide b.leftFilm)
      (b.R.tip_face b.coherent d.right b.rightSide b.rightFilm)⟩

namespace Chart
variable (b : Chart c d n)

theorem build_left : (west b.build).side = b.L.armMap := by
  apply NatTrans.ext
  funext t a
  exact b.L.read_arm b.coherent a
theorem build_right : (east b.build).side = b.R.armMap := by
  apply NatTrans.ext
  funext t a
  exact b.R.read_arm b.coherent a
theorem build_left_film : (west b.build).film = b.L.movie := by
  apply NatTrans.ext
  funext t a
  exact b.L.read_movie b.coherent a.1 a.2
theorem build_right_film : (east b.build).film = b.R.movie := by
  apply NatTrans.ext
  funext t a
  exact b.R.read_movie b.coherent a.1 a.2

theorem build_tail (i : V.{u} n) (p : (leg i).obj t) :
    ((Right.read (arrow b.build)).maps i).app t p = b.A.app t (strip (n := n) (upTail p)) :=
  b.L.read_node b.coherent i (upTail p)

end Chart

theorem detect {x y : (maps c d) _⦋n⦌}
    (tail : ∀ i : V.{u} n, ∀ t (p : (leg i).obj t),
      ((Right.read (arrow x)).maps i).app t p = ((Right.read (arrow y)).maps i).app t p)
    (wa : (west x).side = (west y).side) (ea : (east x).side = (east y).side)
    (wf : (west x).film = (west y).film) (ef : (east x).film = (east y).film) : x = y := by
  have e : Right.read (arrow x) = Right.read (arrow y) := by
    apply Family.ext
    funext i
    apply NatTrans.ext
    funext t p
    exact tail i t p
  have h : (arrow x).val = (arrow y).val := congrArg Subtype.val
    ((write_read (arrow x)).symm.trans ((congrArg Right.write e).trans (write_read (arrow y))))
  apply Subtype.ext
  apply Joined.ext
  · exact (west x).detect (west y) (congrArg Joined.left (x.property.1.trans y.property.1.symm)) h wa wf
  exact (east x).detect (east y) (congrArg Joined.right (x.property.1.trans y.property.1.symm))
    ((east_tail x).trans (h.trans (east_tail y).symm)) ea ef

theorem Chart.reindex (b : Chart c d n) (b' : Chart c d m) (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (a : b'.A = image θ ≫ b.A)
    (wa : b'.L.armMap = image θ ≫ b.L.armMap) (ea : b'.R.armMap = image θ ≫ b.R.armMap)
    (wf : b'.L.movie = (image θ ▷ I) ≫ b.L.movie)
    (ef : b'.R.movie = (image θ ▷ I) ≫ b.R.movie) :
    b'.build = (maps c d).map θ.op b.build := by
  let x := (maps c d).map θ.op b.build
  apply detect
  · intro i t p
    have e : Right.read (arrow x) = Family.reindex θ (Right.read (arrow b.build)) :=
      (congrArg (fun z => Right.read (X := P) (Y := T) (n := m) z)
        (congrFun ((project c d).naturality θ.op) b.build)).trans (read_naturality (arrow b.build) θ)
    rw [build_tail,e,a]
    change b.A.app t ((image θ).app t (strip (n := m) (upTail p))) =
      ((Right.read (arrow b.build)).maps (act θ i)).app t ((induced θ).app t p)
    rw [build_tail]
    apply congrArg (b.A.app t)
    apply OrderHom.ext
    funext r
    ext j
    change (∃ y, y ∈ strip (n := m) (upTail p) r ∧ act θ y = j) ↔ _
    erw [strip_mem ((induced θ).app t p),induced_mem]
    exact exists_congr (fun y => and_congr_left' (strip_mem p r y))
  · rw [build_left,wa,(west b.build).side_reindex (west x) θ rfl,build_left]
  · rw [build_right,ea,(east b.build).side_reindex (east x) θ rfl,build_right]
  · rw [build_left_film,wf,(west b.build).film_reindex (west x) θ rfl,build_left_film]
  rw [build_right_film,ef,(east b.build).film_reindex (east x) θ rfl,build_right_film]

end GLCFoundations.CoherentNerve.Span.Under
