import GLCSignedCospanRecord

/-! # Rebuild actual reflectedMaps simplices from the deformed coordinates -/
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
set_option maxHeartbeats 500000

set_option maxHeartbeats 1200000 in
def rebuildChart (r : Recording k T (signed f g) (Box n)) (b : Time n)
    (hc : Coherent (r.encode.sweep b).main)
    (hz : (r.encode.sweep b).Clean)
    (hd : (r.encode.sweep b).pull (clearBox n) = (baseRecord k T f g d n).encode) :
    letI := mappingSimplicialCategory (A := A) k
    Chart (center k f g) d n := by
  letI := mappingSimplicialCategory (A := A) k
  let c := r.encode.sweep b
  refine ⟨c.main,hc,⟨leftArm c,leftFilm c,?_,?_,?_⟩,
    ⟨rightArm c,rightFilm c,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro t a
    have e : c.L.app t (a,clock t 1) = res k T D t (c.armMap.app t a) := Channels.finish b r a
    refine Eq.trans ?_ (res_unit k T f t ((leftArm c).app t a)).symm
    change (show (M k T F).obj t from c.L.app t (a,clock t 1)) +
      res k T g t (res k T biprod.snd t (c.armMap.app t a)) =
        res k T f t (res k T biprod.fst t (c.armMap.app t a))
    rw [e,signed_res,sub_add_cancel]
  · intro t a i _
    exact (shortL k T f g t (c.main.app t a)).symm
  · intro t a i h p
    refine Eq.trans ?_ (longL k T f g t p (c.main.app t a)).symm
    have e : c.L.app t (a,p) = (FiberCone.whisker k T D).app t (c.main.app t a,p) := by
      rw [c.L_zero a p (hz.1 h p),c.R_zero a p (hz.2 h p),add_zero]
    exact congrArg (fun x : (M k T F).obj t => x + res k T g t ((rightArm c).app t a)) e
  · intro t a
    refine Eq.trans ?_ (res_unit k T g t ((rightArm c).app t a)).symm
    change (show (M k T F).obj t from c.R.app t (a,clock t 1)) +
      res k T g t ((rightArm c).app t a) = _
    rw [c.R_zero _ _ (Channels.ends_v b r a),zero_add]
  · intro t a i _
    exact (shortR k T f g t (c.main.app t a)).symm
  · intro t a i h p
    refine Eq.trans ?_ (longR k T f g t p (c.main.app t a)).symm
    change (show (M k T F).obj t from c.R.app t (a,p)) +
      res k T g t ((rightArm c).app t a) = _
    exact (congrArg (fun x : (M k T F).obj t => x + res k T g t ((rightArm c).app t a))
      (c.R_zero a p (hz.2 h p))).trans (zero_add _)
  · intro t a
    exact congrArg (fun x : (M k T F).obj t => x + res k T g t ((rightArm c).app t a))
      (Channels.middle b r a)
  · intro t
    exact congrFun (NatTrans.congr_app ((congrArg leftArm hd).trans
      (leftArm_encode (tipFrame k T f g d n))) t) (empty n t)
  · intro t
    exact congrFun (NatTrans.congr_app ((congrArg rightArm hd).trans
      (rightArm_encode (tipFrame k T f g d n))) t) (empty n t)
  · intro t p
    exact congrFun (NatTrans.congr_app ((congrArg leftFilm hd).trans
      (leftFilm_encode (tipFrame k T f g d n))) t) (empty n t,p)
  · intro t p
    exact congrFun (NatTrans.congr_app ((congrArg rightFilm hd).trans
      (rightFilm_encode (tipFrame k T f g d n))) t) (empty n t,p)

structure Sweep (n : ℕ) where
  input : Recording k T (signed f g) (Box n)
  time : Time n
  coherent : Coherent (input.encode.sweep time).main
  clean : (input.encode.sweep time).Clean
  tip : (input.encode.sweep time).pull (clearBox n) = (baseRecord k T f g d n).encode

namespace Sweep
variable {k T f g d} (u : Sweep k T f g d n)

abbrev output := u.input.encode.sweep u.time
abbrev chart := rebuildChart k T f g d u.input u.time u.coherent u.clean u.tip
def build : (reflectedMaps k T f g d) _⦋n⦌ :=
  letI := mappingSimplicialCategory (A := A) k
  u.chart.build

theorem reindex (w : Sweep k T f g d m) (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (h : w.output = u.output.pull (image θ)) :
    w.build = (reflectedMaps k T f g d).map θ.op u.build := by
  letI := mappingSimplicialCategory (A := A) k
  exact u.chart.reindex w.chart θ (congrArg Channels.main h)
    (congrArg leftArm h) (congrArg rightArm h) (congrArg leftFilm h) (congrArg rightFilm h)

theorem same (w : Sweep k T f g d n) (h : w.output = u.output) : w.build = u.build := by
  letI := mappingSimplicialCategory (A := A) k
  apply Under.detect
  · intro i t p
    exact (w.chart.build_tail i p).trans ((congrFun (NatTrans.congr_app
      (congrArg Channels.main h) t) _).trans (u.chart.build_tail i p).symm)
  · exact w.chart.build_left.trans ((congrArg leftArm h).trans u.chart.build_left.symm)
  · exact w.chart.build_right.trans ((congrArg rightArm h).trans u.chart.build_right.symm)
  · exact w.chart.build_left_film.trans ((congrArg leftFilm h).trans u.chart.build_left_film.symm)
  exact w.chart.build_right_film.trans ((congrArg rightFilm h).trans u.chart.build_right_film.symm)

theorem recover (x : (reflectedMaps k T f g d) _⦋n⦌)
    (h : u.output = (capture k T f g d x).encode) : u.build = x := by
  letI := mappingSimplicialCategory (A := A) k
  apply Under.detect
  · intro i t p
    let a := strip (n := n) (upTail p)
    have e := congrArg Channels.main (capture_post k T f g d x i)
    refine (u.chart.build_tail i p).trans ((congrFun (NatTrans.congr_app
      (congrArg Channels.main h) t) a).trans ?_)
    refine (congrFun (NatTrans.congr_app e t) ⟨a,through_tail p⟩).trans ?_
    exact congrArg (((Right.read (arrow x)).maps i).app t) (suffix_tail p)
  · exact u.chart.build_left.trans ((congrArg leftArm h).trans (leftArm_encode (frame k T f g d x)))
  · exact u.chart.build_right.trans ((congrArg rightArm h).trans (rightArm_encode (frame k T f g d x)))
  · exact u.chart.build_left_film.trans ((congrArg leftFilm h).trans (leftFilm_encode (frame k T f g d x)))
  exact u.chart.build_right_film.trans ((congrArg rightFilm h).trans (rightFilm_encode (frame k T f g d x)))

end Sweep
end GLCFoundations.SignedCospan
