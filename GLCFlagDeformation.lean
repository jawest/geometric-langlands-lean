import GLCFlagPrism

/-!
# Deforming compatible families relative to the last-vertex embedding

This construction works for any simplicial retraction R. Sample the
input family along the switch, using the cut to pull back the time
coordinate, then apply R in the dimension of the sampled flag.
-/

open CategoryTheory Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Right.Prism
open Corner
variable {n m d l : ℕ} {i i' : V.{u} n} {j j' : V.{u} m} {K L : SSet.{u}}

open MonoidalCategory

theorem sample_pull (z : Family K n) (a : (leg i) _⦋m⦌) (t : Time m) (θ : ⦋d⦌ ⟶ ⦋m⦌) :
    sample z ((leg i).map θ.op a) (θ ≫ t) = Family.reindex θ (sample z a t) := by
  apply Family.ext
  funext p
  apply NatTrans.ext
  funext s b
  exact congrArg ((z.maps i).app s) (switch_send (d := s.unop.len) θ a t b)

theorem sample_push (z : Family K n) (a : (leg j) _⦋d⦌) (t : Time d) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    sample (Family.reindex θ z) a t = sample z (send θ a) t := by
  apply Family.ext
  funext p
  apply NatTrans.ext
  funext s b
  exact congrArg ((z.maps (act θ j)).app s) (send_switch (d := s.unop.len) θ a t b)

theorem sample_prefix (z : Family K n) (p : (paths (old i) (old i')) _⦋m⦌)
    (a : (leg i') _⦋m⦌) (t : Time m) : sample z (join p a) t = sample z a t := by
  apply Family.ext
  funext j
  apply NatTrans.ext
  funext s b
  exact outer_prefix (d := s.unop.len) z p a t b

variable (R : flags K ⟶ K)

def deform (z : Family K n) (t : Time n) : Family K n where
  maps i := {
    app s a := R.app s (sample (m := s.unop.len) z a (arr (cut a) ≫ t))
    naturality := by
      intro r s θ
      funext a
      refine Eq.trans ?_ (congrFun (R.naturality θ) (sample (m := r.unop.len) z a
        (arr (cut a) ≫ t)))
      exact congrArg (R.app s) (sample_pull (m := r.unop.len) z a
        (arr (cut a) ≫ t) (arr θ.unop)) }
  prepend i j s p a := by
    dsimp only
    rw [cut_join, sample_prefix]

theorem deform_pull (z : Family K n) (t : Time n) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    deform R (Family.reindex θ z) (θ ≫ t) = Family.reindex θ (deform R z t) := by
  apply Family.ext
  funext j
  apply NatTrans.ext
  funext s b
  change R.app s (sample (m := s.unop.len) (Family.reindex θ z) b (arr (cut b) ≫ θ ≫ t)) =
    R.app s (sample (m := s.unop.len) z (send (d := s.unop.len) θ b)
      (arr (cut (send (d := s.unop.len) θ b)) ≫ t))
  rw [sample_push, show cut (send (d := s.unop.len) θ b) = _ from cut_push θ b]
  rfl

theorem deform_start (z : Family K n) :
    deform R z (SimplexCategory.const _ _ 0) = (embed K).app (op ⦋n⦌) (R.app _ z) := by
  apply Family.ext
  funext i
  apply NatTrans.ext
  funext s a
  refine Eq.trans ?_ (congrFun (R.naturality (cut a).op) z)
  exact congrArg (R.app s) (sample_start (m := s.unop.len) z a)

theorem deform_end (h : embed K ≫ R = 𝟙 _) (z : Family K n) :
    deform R z (SimplexCategory.const _ _ 1) = z := by
  apply Family.ext
  funext i
  apply NatTrans.ext
  funext s a
  refine Eq.trans ?_ (congrFun (NatTrans.congr_app h s) ((z.maps i).app s a))
  exact congrArg (R.app s) (sample_end (m := s.unop.len) z a)

theorem deform_relative (h : embed K ≫ R = 𝟙 _) (x : K _⦋n⦌) (t : Time n) :
    deform R ((embed K).app _ x) t = (embed K).app _ x := by
  apply Family.ext
  funext i
  apply NatTrans.ext
  funext s a
  refine Eq.trans ?_ (congrFun (NatTrans.congr_app h s) (K.map (cut a).op x))
  exact congrArg (R.app s) (sample_embed (m := s.unop.len) x a (arr (cut a) ≫ t))

theorem deform_map {R' : flags L ⟶ L} (f : K ⟶ L) (h : flagsMap f ≫ R' = R ≫ f)
    (z : Family K n) (t : Time n) :
    deform R' ((flagsMap f).app _ z) t = (flagsMap f).app _ (deform R z t) := by
  apply Family.ext
  funext i
  apply NatTrans.ext
  funext s a
  exact congrFun (NatTrans.congr_app h s) (sample (m := s.unop.len) z a (arr (cut a) ≫ t))

/-- The universe lift matches the universe of the coherent nerve. -/
def cylinder : SSet.uliftFunctor.{v}.obj (flags K) ⊗ Δ[1] ⟶ SSet.uliftFunctor.{v}.obj (flags K) where
  app _ x := ULift.up (deform R x.1.down x.2.down)
  naturality _ _ θ := by
    funext x
    exact congrArg ULift.up (deform_pull R x.1.down x.2.down (arr θ.unop))

end GLCFoundations.CoherentNerve.Right.Prism
