import GLCDualFinite

/-! # The two actual comparison edges into the limit of the intersection -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cones
open Right (arr)
open Span (reverse turn turn_comp turn_turn turn_id)
open Span.Under (RightInitial)
open Reflection (reverse_face reverse_quasi unreverse)
variable {m n p q : ℕ} {X Y K L S : SSet.{u}}

open Cocones.Assembly (Comparisons)
variable {P R : SSet.{u}} {f : R ⟶ K} {g : R ⟶ L} {i : K ⟶ P} {j : L ⟶ P}
  (h : IsPushout f g i j) (d : P ⟶ S)
  (x : (over (i ≫ d)) _⦋0⦌) (y : (over (j ≫ d)) _⦋0⦌)
  (b : (over (f ≫ i ≫ d)) _⦋0⦌)

def reverseEquiv : SSet.{u} ≌ SSet.{u} where
  functor := reversal
  inverse := reversal
  unitIso := NatIso.ofComponents (fun K => (unreverse K).symm) (by intros; rfl)
  counitIso := NatIso.ofComponents unreverse (by intros; rfl)
  functor_unitIso_comp := by intro; rfl

include h in
theorem flipped : IsPushout (revMap f) (revMap g) (revMap i) (revMap j) :=
  h.map reverseEquiv.functor

theorem rev_mono [Mono g] : Mono (revMap g) :=
  (NatTrans.mono_iff_mono_app _).mpr ((NatTrans.mono_iff_mono_app g).mp inferInstance)

abbrev Edges := Comparisons (flipped h) (revMap d)
    (toCocone (d := i ≫ d) x) (toCocone (d := j ≫ d) y) (toCocone (d := f ≫ i ≫ d) b)

theorem edges (hb : IsLimitVertex _ b) : Nonempty (Edges h d x y b) :=
  Cocones.Assembly.comparisons _ _ _ _ _ ((limit_iff _ _).mp hb)

theorem face_from {a : K ⟶ S} (z : (Cocones.under (revMap a)) _⦋1⦌) (l : Fin 2) :
    (over a).δ l.rev (fromCocone z) = fromCocone ((Cocones.under (revMap a)).δ l z) := by
  have e := FunctorToTypes.naturality _ _ (comparison a).inv (SimplexCategory.δ l).op z
  change _ = (reverse (over a)).δ l _ at e
  rw [reverse_face] at e
  exact e.symm

theorem from_restrict {a : K ⟶ S} (s : R ⟶ K) {v : R ⟶ S} (e : s ≫ a = v)
    (z : (over a) _⦋0⦌) :
    fromCocone (d := v) ((Cocones.restrict (revMap s)
      (show revMap s ≫ revMap a = revMap v from e ▸ rfl)).app _ (toCocone z)) =
      (restrict s e).app _ z := by
  have E := congrFun (NatTrans.congr_app (comparison_restrict a s e) (op ⦋0⦌)) z
  exact (congrArg (fromCocone (d := v) (n := 0)) E.symm).trans (restore _)

variable {h d x y b} (c : Edges h d x y b)
def left : (over (f ≫ i ≫ d)) _⦋1⦌ := fromCocone c.α
def right : (over (f ≫ i ≫ d)) _⦋1⦌ := fromCocone c.β

include c in
theorem endpoints :
    (over _).δ 1 (left c) = (restrict f rfl).app _ x ∧
    (over _).δ 1 (right c) = (restrict g (Cocones.boundary_eq h d)).app _ y ∧
    (over _).δ 0 (left c) = b ∧ (over _).δ 0 (right c) = b := by
  refine ⟨(face_from (a := f ≫ i ≫ d) c.α 0).trans ?_,(face_from (a := f ≫ i ≫ d) c.β 0).trans ?_,
    (face_from (a := f ≫ i ≫ d) c.α 1).trans ?_,(face_from (a := f ≫ i ≫ d) c.β 1).trans ?_⟩
  · exact (congrArg (fromCocone (d := f ≫ i ≫ d) (n := 0)) c.endL).trans (from_restrict f rfl x)
  · exact (congrArg (fromCocone (d := f ≫ i ≫ d) (n := 0)) c.endR).trans
      (from_restrict g (Cocones.boundary_eq h d) y)
  · exact (congrArg (fromCocone (d := f ≫ i ≫ d) (n := 0)) c.startL).trans (restore _)
  · exact (congrArg (fromCocone (d := f ≫ i ≫ d) (n := 0)) c.startR).trans (restore _)

end GLCFoundations.CoherentNerve.Cones
