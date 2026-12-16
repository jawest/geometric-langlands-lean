import GLCSignedCospanFrame
import GLCSignedCospanPost

/-! # Extract signed cone coordinates from incoming simplices in the reflected undercategory -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex Preadditive
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.SignedCospan
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule PathExtension EndpointPath
open FiberCone FiberCone.Cospan FiberCone.Cospan.Terminal
open ConeTrack (sumFilm lower upper glue glue_triangles)
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G Z : CochainComplex A ℤ}
variable (f : G ⟶ F) (g : Z ⟶ F) [HasBinaryBiproduct G Z]
  [HasHomotopyCofiber (signed f g)]
local notation "D" => signed f g
local notation "P" => FiberCone.obj (signed f g)
variable (d : Tip k T f g) {n m : ℕ}
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

def reflectedMaps : SSet.{max u v} :=
  letI := mappingSimplicialCategory (A := A) k
  Under.maps (center k f g) d

def tipFrame (n : ℕ) : Frame k T f g (Box n) := by
  letI := mappingSimplicialCategory (A := A) k
  let p : Box n ⟶ leg (first.{u} 0) :=
    { app := fun t _ => direct t, naturality := fun _ _ _ => by funext a; exact flags_ext (fun _ => rfl) }
  refine ⟨p ≫ arm d.left (first 0),p ≫ arm d.right (first 0),
    (p ▷ I) ≫ Span.track d.left (first 0),(p ▷ I) ≫ Span.track d.right (first 0),?_,?_,?_⟩
  · exact fun t _ => track_shared d (i := first 0) (direct t)
  · exact fun t _ => (track_end d.left (i := first 0) (direct t)).trans
      (res_unit k T f t ((arm d.left (first 0)).app t (direct t)))
  exact fun t _ => (track_end d.right (i := first 0) (direct t)).trans
    (res_unit k T g t ((arm d.right (first 0)).app t (direct t)))

variable (x : (reflectedMaps k T f g d) _⦋n⦌)

def frame : Frame k T f g (Box n) := by
  letI := mappingSimplicialCategory (A := A) k
  refine ⟨(west x).side,(east x).side,(west x).film,(east x).film,?_,?_,?_⟩
  · intro t a
    exact ((west x).film_stairs (m := t.unop.len) a (clock t 0)).symm.trans
      ((track_shared (Under.square (m := t.unop.len) x a) (i := first _) (stairs _)).trans
        ((east x).film_stairs (m := t.unop.len) a (clock t 0)))
  · exact fun t a => ((west x).finish a).trans (res_unit k T f t ((west x).side.app t a))
  exact fun t a => ((east x).finish a).trans (res_unit k T g t ((east x).side.app t a))

abbrev baseRecord (n : ℕ) := (tipFrame k T f g d n).pack
abbrev capture := (frame k T f g d x).pack

theorem capture_empty : (capture k T f g d x).pull (clearBox n) = baseRecord k T f g d n := by
  letI := mappingSimplicialCategory (A := A) k
  have w := congrArg Joined.left x.property.2
  have e := congrArg Joined.right x.property.2
  unfold capture baseRecord
  rw [← Frame.pack_pull]
  apply congrArg Frame.pack
  apply Frame.ext <;> apply NatTrans.ext <;> funext t a
  · exact (west x).side_empty d.left w
  · exact (east x).side_empty d.right e
  · exact (west x).film_empty d.left w a.2
  exact (east x).film_empty d.right e a.2

theorem capture_pull (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    capture k T f g d ((reflectedMaps k T f g d).map θ.op x) = (capture k T f g d x).pull (image θ) := by
  letI := mappingSimplicialCategory (A := A) k
  let y := (reflectedMaps k T f g d).map θ.op x
  unfold capture
  rw [← Frame.pack_pull]
  apply congrArg Frame.pack
  exact Frame.ext ((west x).side_reindex (west y) θ rfl) ((east x).side_reindex (east y) θ rfl)
    ((west x).film_reindex (west y) θ rfl) ((east x).film_reindex (east y) θ rfl)

def tailPart (i : V.{u} n) : subface i ⟶ underlying (M k T P) :=
  letI := mappingSimplicialCategory (A := A) k
  legPart i ≫ (Right.read (arrow x)).maps i

set_option maxHeartbeats 1000000 in
theorem capture_post (i : V.{u} n) :
    (capture k T f g d x).encode.pull (inc i) =
      ⟨tailPart k T f g d x i,zeroOn _ _,zeroOn _ _⟩ := by
  letI := mappingSimplicialCategory (A := A) k
  let c := center k f g
  let j := tailPart k T f g d x i
  rw [← Recording.encode_pull]
  have hw := congrArg Joined.left x.property.1
  have he := congrArg Joined.right x.property.1
  have l (t) (a : (subface i).obj t) :
      (west x).side.app t a.val = res k T (biprod.fst : G ⊞ Z ⟶ G) t
        (res k T (π D) t (j.app t a)) :=
    ((west x).factor c.left (arrow x) hw rfl a.property (clock t 0)
      (d := 1) (west x).mid_eq (at_mid _)).trans (shortL k T f g t (j.app t a))
  have r (t) (a : (subface i).obj t) :
      (east x).side.app t a.val = res k T (biprod.snd : G ⊞ Z ⟶ Z) t
        (res k T (π D) t (j.app t a)) :=
    ((east x).factor c.right (arrow x) he (east_tail x) a.property (clock t 0)
      (d := 1) (east x).mid_eq (at_mid _)).trans (shortR k T f g t (j.app t a))
  apply Recording.encode_post
  · apply NatTrans.ext
    funext t a
    change merge k T ((west x).side.app t a.val) ((east x).side.app t a.val) =
      res k T (π D) t (j.app t a)
    rw [l t a,r t a,merge_split]
  · apply NatTrans.ext
    funext t a
    have e := ((west x).factor c.left (arrow x) hw rfl a.1.property a.2
      (d := 0) (west x).src_eq (at_src _)).trans (longL k T f g t a.2 (j.app t a.1))
    change (show (M k T F).obj t from (west x).film.app t (a.1.val,a.2)) -
      res k T g t ((east x).side.app t a.1.val) = (FiberCone.whisker k T D).app t (j.app t a.1,a.2)
    rw [r t a.1]
    exact sub_eq_iff_eq_add.mpr e
  apply NatTrans.ext
  funext t a
  have e := ((east x).factor c.right (arrow x) he (east_tail x) a.1.property a.2
    (d := 0) (east x).src_eq (at_src _)).trans (longR k T f g t a.2 (j.app t a.1))
  change (show (M k T F).obj t from (east x).film.app t (a.1.val,a.2)) -
    res k T g t ((east x).side.app t a.1.val) = 0
  rw [r t a.1]
  exact sub_eq_zero.mpr e

theorem capture_coherent : Coherent (capture k T f g d x).encode.main := by
  intro t a b i h h' e
  letI := mappingSimplicialCategory (A := A) k
  have p := NatTrans.congr_app (congrArg Channels.main (capture_post k T f g d x i)) t
  refine (congrFun p ⟨a,h⟩).trans (Eq.trans ?_ (congrFun p ⟨b,h'⟩).symm)
  exact congrArg (((Right.read (arrow x)).maps i).app t) (suffix_same i h h' e)

end GLCFoundations.SignedCospan
