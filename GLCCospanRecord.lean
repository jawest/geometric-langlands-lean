import GLCCospanEncoding
import GLCCospanDirection
import GLCSpanSubface

/-! # Record all flags of an actual undercategory mapping simplex -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FiberCone.Cospan.Terminal
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule PathExtension EndpointPath
open ConeTrack (rightMaps rightIso sumFilm swapTimes)
open ConeTrack.Lift
open scoped ZeroObject
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G : CochainComplex A ℤ} (f : F ⟶ G)
  [HasHomotopyCofiber f] [HasZeroObject (CochainComplex A ℤ)]
  (d : (dualFiber k T f 0) _⦋0⦌) {n m : ℕ}

variable {t : SimplexCategoryᵒᵖ}

def tipRecord (n : ℕ) : Recording k T f (Box n) := by
  letI := mappingSimplicialCategory (A := A) k
  let p : Box n ⟶ leg (first.{u} 0) :=
    { app := fun t _ => direct t, naturality := fun _ _ _ => by funext a; exact flags_ext (fun _ => rfl) }
  refine ⟨p ≫ arm d.left (first 0),(p ▷ I) ≫ Span.track d.left (first 0),
    (p ▷ I) ≫ Span.track d.right (first 0),?_,?_,?_⟩
  · apply NatTrans.ext
    funext t a
    exact track_shared d (i := first 0) (direct t)
  · rw [← postcomposition]
    apply NatTrans.ext
    funext t a
    exact track_end d.left (i := first 0) (direct t)
  apply NatTrans.ext
  funext t a
  exact (track_end d.right (i := first 0) (direct t)).trans
    (zero_comp_apply (G := G) (Z := 0) k T t _)

variable (x : (coneMorphisms k T f d) _⦋n⦌)
def record : Recording k T f (Box n) := by
  letI := mappingSimplicialCategory (A := A) k
  refine ⟨(west x).side,(west x).film,(east x).film,?_,?_,?_⟩
  · apply NatTrans.ext
    funext t a
    exact ((west x).film_stairs (m := t.unop.len) a (clock t 0)).symm.trans
      ((track_shared (Under.square (m := t.unop.len) x a) (i := first _) (stairs _)).trans
        ((east x).film_stairs (m := t.unop.len) a (clock t 0)))
  · rw [← postcomposition]
    apply NatTrans.ext
    funext t a
    exact (west x).finish a
  apply NatTrans.ext
  funext t a
  exact ((east x).finish a).trans (zero_comp_apply (G := G) (Z := 0) k T t _)

theorem record_empty : (record k T f d x).pull (clearBox n) = tipRecord k T f d n := by
  letI := mappingSimplicialCategory (A := A) k
  have w := congrArg Joined.left x.property.2
  have e := congrArg Joined.right x.property.2
  apply Recording.ext <;> apply NatTrans.ext <;> funext t a
  · exact (west x).side_empty d.left w
  · exact (west x).film_empty d.left w a.2
  exact (east x).film_empty d.right e a.2

theorem record_pull (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    record k T f d ((coneMorphisms k T f d).map θ.op x) = (record k T f d x).pull (image θ) := by
  letI := mappingSimplicialCategory (A := A) k
  let y := (coneMorphisms k T f d).map θ.op x
  exact Recording.ext ((west x).side_reindex (west y) θ rfl)
    ((west x).film_reindex (west y) θ rfl) ((east x).film_reindex (east y) θ rfl)

theorem east_zero :
    letI := mappingSimplicialCategory (A := A) k
    (east x).side = zeroOn (mappingModule k T 0) _ := by
  letI := mappingSimplicialCategory (A := A) k
  apply NatTrans.ext
  funext t a
  refine ((east x).side_stairs (m := t.unop.len) a).symm.trans ?_
  exact congrFun (NatTrans.congr_app
    (arm_zero (Z := 0) (n := t.unop.len) k T f (Under.square (m := t.unop.len) x a) (i := first _) (isZero_zero _)) t) (stairs _)

set_option maxHeartbeats 400000 in
theorem right_null (b : I.{u}.obj t) (y : (mappingModule k T (obj f)).obj t) :
    letI := mappingSimplicialCategory (A := A) k
    (sHomComp T (obj f) G).app t
      (y,(Span.track (reflected k f).right (first 0)).app t (direct t,b)) =
      (0 : (mappingModule k T G).obj t) := by
  letI := mappingSimplicialCategory (A := A) k
  have hc : (Span.track (reflected k f).right (first 0)).app t (direct t,b) =
      (0 : (mappingModule k (obj f) G).obj t) := by
    exact (track_end (reflected k f).right (i := first 0) (direct t)).trans
      (zero_comp_apply (G := G) (Z := 0) k (obj f) t _)
  rw [hc]
  change composeSimplex k T (obj f) G (n := t.unop.len) 0 y = 0
  rw [composeSimplex,TensorProduct.zero_tmul,map_zero]

def tailMap (i : V.{u} n) : subface i ⟶ underlying (mappingModule k T (obj f)) :=
  letI := mappingSimplicialCategory (A := A) k
  legPart i ≫ (Right.read (arrow x)).maps i

set_option maxHeartbeats 600000 in
theorem record_post (i : V.{u} n) :
    (record k T f d x).encode.pull (inc i) =
      ⟨tailMap k T f d x i,zeroOn _ _,zeroOn _ _⟩ := by
  letI := mappingSimplicialCategory (A := A) k
  let c := reflected k f
  rw [← Recording.encode_pull]
  have hw := congrArg Joined.left x.property.1
  have he := congrArg Joined.right x.property.1
  apply Recording.encode_post
  · rw [← postcomposition]
    apply NatTrans.ext
    funext t a
    refine ((west x).factor c.left (arrow x) hw rfl a.property (clock t 0)
      (d := 1) (west x).mid_eq (at_mid _)).trans ?_
    change (sHomComp (op F) (op (obj f)) (op T)).app t
      ((arm (reflected k f).left (first 0)).app t (direct t),_) = _
    rw [square_arm]
    rfl
  · apply NatTrans.ext
    funext t a
    refine ((west x).factor c.left (arrow x) hw rfl a.1.property a.2
      (d := 0) (west x).src_eq (at_src _)).trans ?_
    change (sHomComp (op G) (op (obj f)) (op T)).app t
      ((Span.track (reflected k f).left (first 0)).app t (direct t,a.2),_) = _
    rw [square_track]
    rfl
  apply NatTrans.ext
  funext t a
  exact ((east x).factor c.right (arrow x) he (east_tail x) a.1.property a.2
    (d := 0) (east x).src_eq (at_src _)).trans (right_null k T f a.2 ((tailMap k T f d x i).app t a.1))

theorem record_coherent : Coherent (record k T f d x).encode.main := by
  intro t a b i h h' e
  letI := mappingSimplicialCategory (A := A) k
  have p := NatTrans.congr_app (congrArg Channels.main (record_post k T f d x i)) t
  refine (congrFun p ⟨a,h⟩).trans (Eq.trans ?_ (congrFun p ⟨b,h'⟩).symm)
  exact congrArg (((Right.read (arrow x)).maps i).app t) (suffix_same i h h' e)

end GLCFoundations.FiberCone.Cospan.Terminal
