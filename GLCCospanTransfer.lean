import GLCCospanRecord
import GLCCospanSweep

/-! # Reconstructing the interval of actual undercategory morphisms -/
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

variable (r : Recording k T f (Box n)) (b : Time n)

set_option maxRecDepth 4096
set_option maxHeartbeats 600000 in
def reassemble (hc : Coherent (r.encode.sweep b).main)
    (hz : (r.encode.sweep b).Clean)
    (hd : (r.encode.sweep b).pull (clearBox n) = (tipRecord k T f d n).encode) :
    letI := mappingSimplicialCategory (A := A) k
    Chart (reflected k f) d n := by
  letI := mappingSimplicialCategory (A := A) k
  let c := r.encode.sweep b
  refine ⟨c.main,hc,⟨c.armMap,c.L,?_,?_,?_⟩,⟨zeroOn (mappingModule k T 0) _,c.R,?_,?_,?_⟩,
    fun _ a => Channels.middle b r a,?_,?_,?_,?_⟩
  · intro t a
    have e := Channels.finish b r a
    rw [← postcomposition] at e
    exact e
  · intro t a i _
    rw [square_arm]
    exact (congrFun (NatTrans.congr_app (postcomposition k T (π f)) t)
      (c.main.app t a)).symm
  · intro t a i h p
    rw [Channels.L_zero _ _ _ (hz.1 h p),Channels.R_zero _ _ _ (hz.2 h p),add_zero,square_track]
    rfl
  · intro t a
    exact (Channels.R_zero _ _ _ (Channels.ends_v b r a)).trans
      (zero_comp_apply (G := G) (Z := 0) k T t (0 : (mappingModule k T 0).obj t)).symm
  · intro t a i _
    rw [arm_zero k (obj f) f _ (isZero_zero _)]
    change 0 = composeSimplex k T (obj f) 0 (n := t.unop.len) 0 (c.main.app t a)
    rw [composeSimplex,TensorProduct.zero_tmul,map_zero]
  · intro t a i h p
    exact (c.R_zero a p (hz.2 h p)).trans (right_null k T f p (c.main.app t a)).symm
  · intro t
    exact congrFun (NatTrans.congr_app ((congrArg Channels.armMap hd).trans
      (tipRecord k T f d n).encode_arm) t) (empty n t)
  · intro t
    rw [arm_zero k T f d (isZero_zero _)]
    rfl
  · intro t p
    exact congrFun (NatTrans.congr_app ((congrArg Channels.L hd).trans
      (tipRecord k T f d n).encode_left) t) (empty n t,p)
  intro t p
  exact congrFun (NatTrans.congr_app ((congrArg Channels.R hd).trans
    (tipRecord k T f d n).encode_right) t) (empty n t,p)

structure Motion (n : ℕ) where
  input : Recording k T f (Box n)
  time : Time n
  coherent : Coherent (input.encode.sweep time).main
  clean : (input.encode.sweep time).Clean
  tip : (input.encode.sweep time).pull (clearBox n) = (tipRecord k T f d n).encode

namespace Motion
variable {k T f d} (u : Motion k T f d n)

abbrev output := u.input.encode.sweep u.time
abbrev chart := reassemble k T f d u.input u.time u.coherent u.clean u.tip
def build : (coneMorphisms k T f d) _⦋n⦌ :=
  letI := mappingSimplicialCategory (A := A) k
  u.chart.build

theorem reindex (w : Motion k T f d m) (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (h : w.output = u.output.pull (image θ)) :
    w.build = (coneMorphisms k T f d).map θ.op u.build := by
  letI := mappingSimplicialCategory (A := A) k
  exact u.chart.reindex w.chart θ (congrArg Channels.main h)
    (congrArg Channels.armMap h) rfl (congrArg Channels.L h) (congrArg Channels.R h)

theorem same (w : Motion k T f d n) (h : w.output = u.output) : w.build = u.build := by
  letI := mappingSimplicialCategory (A := A) k
  apply Under.detect
  · intro i t p
    exact (w.chart.build_tail i p).trans ((congrFun (NatTrans.congr_app
      (congrArg Channels.main h) t) _).trans (u.chart.build_tail i p).symm)
  · exact w.chart.build_left.trans ((congrArg Channels.armMap h).trans u.chart.build_left.symm)
  · exact w.chart.build_right.trans u.chart.build_right.symm
  · exact w.chart.build_left_film.trans ((congrArg Channels.L h).trans u.chart.build_left_film.symm)
  exact w.chart.build_right_film.trans ((congrArg Channels.R h).trans u.chart.build_right_film.symm)

theorem recover (x : (coneMorphisms k T f d) _⦋n⦌)
    (h : u.output = (record k T f d x).encode) : u.build = x := by
  letI := mappingSimplicialCategory (A := A) k
  apply Under.detect
  · intro i t p
    let a := strip (n := n) (upTail p)
    have e := congrArg Channels.main (record_post k T f d x i)
    refine (u.chart.build_tail i p).trans ((congrFun (NatTrans.congr_app
      (congrArg Channels.main h) t) a).trans ?_)
    refine (congrFun (NatTrans.congr_app e t) ⟨a,through_tail p⟩).trans ?_
    exact congrArg (((Right.read (arrow x)).maps i).app t) (suffix_tail p)
  · exact u.chart.build_left.trans ((congrArg Channels.armMap h).trans (record k T f d x).encode_arm)
  · exact u.chart.build_right.trans (east_zero k T f d x).symm
  · exact u.chart.build_left_film.trans ((congrArg Channels.L h).trans (record k T f d x).encode_left)
  exact u.chart.build_right_film.trans ((congrArg Channels.R h).trans (record k T f d x).encode_right)

end Motion
end GLCFoundations.FiberCone.Cospan.Terminal
