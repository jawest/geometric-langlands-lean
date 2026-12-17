import GLCSweepPrefix
/-! # Integration of the sampled path family -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q l r : ℕ}
variable (c : (fiber T X) _⦋n⦌) (d : StringOf X p)
  {i i' : V.{u} p} {j j' : V.{u} n}
open Right.Prism
variable {x y : V.{u} m}
variable (a : (cross i j) _⦋m⦌) (τ : Prism.Time n) (b : (Right.leg x) _⦋l⦌)

def sampled : Family (underlying (M T X (atStage X d i))) m where
  maps x := {
    app s w := read T X c d (sweep (l := s.unop.len) a τ w)
    naturality := by
      intro r s θ
      funext w
      exact read_map T X c d (sweep (l := r.unop.len) a τ w) θ }
  prepend _ _ s p b := inner T X c d (l := s.unop.len) a τ b p

def value (τ : Prism.Time n) (a : (cross i j).obj t) : (M T X (atStage X d i)).obj t :=
  (Integration.retract (M T X (atStage X d i))).app t (sampled T X c d (m := t.unop.len) a τ)

theorem sampled_pull (θ : ⦋l⦌ ⟶ ⦋m⦌) :
    sampled T X c d ((cross i j).map θ.op a) τ = Family.reindex θ (sampled T X c d a τ) := by
  apply Family.ext
  funext x
  apply NatTrans.ext
  funext s w
  exact congrArg (read T X c d (t := s)) (sweep_send (l := s.unop.len) τ w θ a)

theorem value_map (a : (cross i j).obj t) (θ : t ⟶ s) :
    value T X c d τ ((cross i j).map θ a) =
      ((M T X (atStage X d i)).map θ).hom (value T X c d τ a) := by
  let u := Integration.retract (M T X (atStage X d i))
  exact (congrArg (u.app s) (sampled_pull T X c d (m := t.unop.len) a τ (arr θ.unop))).trans
    (congrFun (u.naturality θ) (sampled T X c d (m := t.unop.len) a τ))

theorem value_tail (a : (cross i j).obj t) (b : (paths (R p j) (R p j')).obj t) :
    value T X c d τ (Right.join a b) = value T X c d τ a := by
  unfold value
  refine congrArg ((Integration.retract (M T X (atStage X d i))).app t) ?_
  apply Family.ext
  funext x
  apply NatTrans.ext
  funext s w
  exact (outerR T X c d (m := t.unop.len) (l := s.unop.len) a τ w b).trans
    (read_tail T X c d (sweep (m := t.unop.len) (l := s.unop.len) a τ w) ((paths _ _).map (cut w).op b))

theorem push_integration {A B : SimplicialObject (ModuleCat.{u} k)} (f : A ⟶ B)
    (u : Family (underlying A) m) (w : Family (underlying B) m)
    (h : ∀ (x : V.{u} m) (s : SimplexCategoryᵒᵖ) (b : (Right.leg x).obj s),
        (w.maps x).app s b = (underlyingMap f).app s ((u.maps x).app s b)) :
    (Integration.retract B).app (op ⦋m⦌) w =
      (underlyingMap f).app (op ⦋m⦌) ((Integration.retract A).app (op ⦋m⦌) u) := by
  have e : w = (flagsMap (underlyingMap f)).app (op ⦋m⦌) u := by
    apply Family.ext
    funext x
    apply NatTrans.ext
    funext s b
    exact h x s b
  rw [e]
  exact congrFun (NatTrans.congr_app (Integration.retract_natural A f) (op ⦋m⦌)) u

theorem value_base (b : (paths (L n i') (L n i)).obj t) (a : (cross i j).obj t)
    (f : atStage X d i' ⟶ atStage X d i) :
    value T X c d τ (Right.join b a) =
      ((BK.spaces T X).map f.op).app t (value T X c d τ a) := by
  refine push_integration (A := M T X (atStage X d i)) (B := M T X (atStage X d i'))
    ((Outgoing.tower T X).map f.op)
    (sampled T X c d (m := t.unop.len) a τ)
    (sampled T X c d (m := t.unop.len) (Right.join b a) τ) ?_
  intro x s w
  exact (outerL T X c d (m := t.unop.len) (l := s.unop.len) a τ w b).trans
    (read_base T X c d ((paths (L n i') (L n i)).map (cut w).op b)
      (sweep (m := t.unop.len) (l := s.unop.len) a τ w) f)

theorem value_reindex (f : ⦋q⦌ ⟶ ⦋p⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) {i : V.{u} q} {j : V.{u} m}
    (a : (cross i j).obj t) :
    value T X ((fiber T X).map g.op c) (res X d f) (g ≫ τ) a =
      value T X c d τ (sendBoth f g a) := by
  unfold value
  refine congrArg ((Integration.retract (M T X (atStage X d (act f i)))).app t) ?_
  apply Family.ext
  funext x
  apply NatTrans.ext
  funext s w
  exact (read_reindex T X c d f g (sweep (m := t.unop.len) (l := s.unop.len) a (g ≫ τ) w)).trans
    (congrArg (read T X c d (t := s)) (send_sweep (m := t.unop.len) (l := s.unop.len) a w f g τ))

end GLCFoundations.FieldStages.Weights.Sweep
