import GLCSquareFaces

/-! # The apex comparison criterion for arbitrary coherent squares

With a fixed span and one known pushout, a comparison to any square
exists and every such comparison tests the pushout property. The dual
statement holds for a fixed cospan and one known pullback.
-/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite Simplicial
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.Square
open Cylinder CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under CoherentNerve.Reflection
variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A]
variable {Q R : Diagram (mappingNerve (A := A) k)}
  {a b : (mappingNerve (A := A) k) _⦋3⦌}
  {f g : (mappingNerve (A := A) k) _⦋1⦌}

theorem pushout_transfer (h : Post Q R a b)
    (e : IsIso (classOf (mappingNerve k) (tip a))) : IsPushout Q ↔ IsPushout R := by
  obtain ⟨d,q,r,t⟩ := h.read
  rw [← t] at e
  exact q.trans ((under_iso k d e).2.trans r.symm)

theorem pullback_transfer (h : Pre Q R a b)
    (e : IsIso (classOf (mappingNerve k) (root a))) : IsPullback Q ↔ IsPullback R := by
  obtain ⟨d,q,r,t⟩ := h.read
  rw [← t] at e
  exact q.trans ((over_iso k d e).2.trans r.symm)

/-- The comparison need not be chosen canonically. -/
theorem pushout_test (h : Post Q R a b) (q : IsPushout Q) :
    IsPushout R ↔ IsIso (classOf (mappingNerve k) (tip a)) := by
  obtain ⟨d,u,v,t⟩ := h.read
  rw [← t]
  exact v.trans (under_criterion k d (u.mp q))

theorem pullback_test (h : Pre Q R a b) (r : IsPullback R) :
    IsPullback Q ↔ IsIso (classOf (mappingNerve k) (root a)) := by
  obtain ⟨d,u,v,t⟩ := h.read
  rw [← t]
  exact u.trans (over_criterion k d (v.mp r))

theorem pushout_iff (s : Starts Q f g) (t : Starts R f g) (q : IsPushout Q) :
    IsPushout R ↔ ∃ a b, Post Q R a b ∧ IsIso (classOf (mappingNerve k) (tip a)) := by
  constructor
  · intro r
    obtain ⟨a,b,h⟩ := post_exists s t q
    exact ⟨a,b,h,(pushout_test k h q).mp r⟩
  rintro ⟨a,b,h,e⟩
  exact (pushout_test k h q).mpr e

theorem pullback_iff (s : Ends Q f g) (t : Ends R f g) (r : IsPullback R) :
    IsPullback Q ↔ ∃ a b, Pre Q R a b ∧ IsIso (classOf (mappingNerve k) (root a)) := by
  constructor
  · intro q
    obtain ⟨a,b,h⟩ := pre_exists s t r
    exact ⟨a,b,h,(pullback_test k h r).mp q⟩
  rintro ⟨a,b,h,e⟩
  exact (pullback_test k h r).mpr e

end GLCFoundations.Square
