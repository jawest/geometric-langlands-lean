import GLCDualCompare
import GLCDualSquare

/-! # Finite limits from terminal vertices and pullbacks

The universal property is terminality in the full cone simplicial set,
including contractions of every incoming mapping space.
-/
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

variable (d : K ⟶ S)

theorem comparison_source :
    (comparison d).hom ≫ Cocones.target (revMap d) = revMap (source d) := rfl

theorem comparison_restrict (i : L ⟶ K) {e : L ⟶ S} (h : i ≫ d = e) :
    revMap (restrict i h) ≫ (comparison e).hom =
      (comparison d).hom ≫ Cocones.restrict (revMap i)
        (show revMap i ≫ revMap d = revMap e from h ▸ rfl) := by
  apply NatTrans.ext
  funext t z
  apply Cocones.ConeData.ext
  · rfl
  apply NatTrans.ext
  funext u x
  rfl

theorem over_quasi [SSet.Quasicategory S] : SSet.Quasicategory (over d) := by
  letI := reverse_quasi S
  letI := Cocones.Assembly.under_quasi (revMap d)
  letI := quasi_iso (comparison d)
  letI := reverse_quasi (reverse (over d))
  exact quasi_iso (unreverse (over d)).symm

def incomingIso (x z : (over d) _⦋0⦌) :
    Reflection.incoming z x ≅ Right.space (S := Cocones.under (revMap d))
      (toCocone x) (toCocone z) :=
  Reflection.mapsIso (comparison d) rfl rfl

theorem limit_iff (x : (over d) _⦋0⦌) :
    IsLimitVertex d x ↔ Cocones.IsColimitVertex (revMap d) (toCocone x) :=
  initial_iff (comparison d) x

theorem has_limit_iff :
    HasLimit d ↔ Cocones.Assembly.HasColimit (revMap d) := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,(limit_iff d x).mp h⟩
  rintro ⟨x,h⟩
  refine ⟨fromCocone x,(limit_iff _ _).mpr ?_⟩
  rw [restore_rev]
  exact h

theorem finite_limit [SSet.Quasicategory S] (hp : HasPullbacks S) {s : S _⦋0⦌}
    (hs : Square.IsFinalVertex s) (fin : Finite (Σ n, K.nonDegenerate n)) :
    HasLimit d := by
  letI := reverse_quasi S
  exact (has_limit_iff d).mpr (Cocones.Assembly.finite_colimit
    (opposite_pushouts hp) (revMap d) hs ((finite_reverse K).mpr fin))

theorem field_limit (k : Type u) [Field k] {T : SSet.{u+1}}
    (a : T ⟶ Square.FieldNerve k) (fin : Finite (Σ n, T.nonDegenerate n)) :
    HasLimit a := by
  letI := (StableSquare.criterion k).quasi
  exact finite_limit a (StableSquare.cospan k) (StableSquare.criterion k).terminal fin

/-- Project-local square criterion augmented with both finite diagram theorems.
The shape and the ambient simplicial set live in the same universe. -/
structure FiniteCriterion (S : SSet.{u}) (z : S _⦋0⦌) : Prop extends StableSquare.Criterion S z where
  limits : ∀ {K : SSet.{u}} (d : K ⟶ S), Finite (Σ n, K.nonDegenerate n) → HasLimit d
  colimits : ∀ {K : SSet.{u}} (d : K ⟶ S), Finite (Σ n, K.nonDegenerate n) →
    Cocones.Assembly.HasColimit d

theorem upgrade {s : S _⦋0⦌} (h : StableSquare.Criterion S s) : FiniteCriterion S s := by
  letI := h.quasi
  exact ⟨h,fun d => finite_limit d h.pullbacks h.terminal,
    fun d => Cocones.Assembly.finite_colimit h.pushouts d h.initial⟩

open scoped ZeroObject

theorem field_criterion (k : Type u) [Field k] :
    FiniteCriterion (Square.FieldNerve k) (StableSquare.vertex k (0 : SquareTotal.Ch k)) :=
  upgrade (StableSquare.criterion k)

end GLCFoundations.CoherentNerve.Cones
