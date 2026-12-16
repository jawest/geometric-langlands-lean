import GLCSquareOpposite

/-! # Transport in full categories of cocones and cones

In both directions the contractions are transported upstairs. For
the converse, any edge between two universal vertices is invertible
in the homotopy category. Project that isomorphism to the apex.
-/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite Simplicial
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.Square
open Cylinder CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under CoherentNerve.Reflection
variable {S : SSet.{u}}

theorem between_initial (e : S _⦋1⦌)
    (h : RightInitial (S.δ 1 e)) (g : RightInitial (S.δ 0 e)) :
    IsIso (classOf S e) :=
  ⟨g.ho.to _, h.ho.hom_ext _ _, g.ho.hom_ext _ _⟩

theorem between_terminal (e : S _⦋1⦌)
    (h : RightInitial (X := reverse S) (S.δ 1 e))
    (g : RightInitial (X := reverse S) (S.δ 0 e)) : IsIso (classOf S e) := by
  apply iso_unreverse e
  apply between_initial
  · rw [reverse_face]; exact g
  rw [reverse_face]; exact h

theorem terminal_iff [SSet.Quasicategory S] {e : S _⦋1⦌} (w : Lifted S e) :
    RightInitial (X := reverse S) (S.δ 1 e) ↔
    RightInitial (X := reverse S) (S.δ 0 e) := by
  refine ⟨fun h => terminal_retract (X := S) _ _ w.b w.diagB ?_ ?_ ?_ h,w.terminal⟩
  · rw [← w.common,w.middle_source]
  · rw [w.second]
  rw [w.second]

variable [SSet.Quasicategory S] {f g : S _⦋1⦌}

theorem under_transfer (e : (under f g) _⦋1⦌)
    (h : Witness S ((target f g).app _ e)) :
    IsIso (classOf (under f g) e) ∧
    (RightInitial ((under f g).δ 1 e) ↔ RightInitial ((under f g).δ 0 e)) := by
  let U := under f g
  letI : SSet.Quasicategory U := Under.quasicategory f g
  letI := reverse_quasi U
  have w : Lifted (reverse U) e :=
    (RightTwo.lifted (E := reverse U) (X := reverse S) (p := oppositeTarget f g) (e := e)
      (oppositeTarget_two f g) (witness_reverse (X := S) _ h)).some
  have b := terminal_iff w
  rw [reverse_face,reverse_face,double_reverse,double_reverse] at b
  exact ⟨iso_unreverse e w.isIso,b.symm⟩

theorem over_transfer (e : (over f g) _⦋1⦌)
    (h : Witness S ((source f g).app _ e)) :
    IsIso (classOf (over f g) e) ∧
    (RightInitial (X := reverse (over f g)) ((over f g).δ 1 e) ↔
     RightInitial (X := reverse (over f g)) ((over f g).δ 0 e)) := by
  letI := over_quasi f g
  have w := ((source_two f g).lifted (e := e) h).some
  exact ⟨w.isIso,terminal_iff w⟩

abbrev IsFinalVertex {X : SSet.{u}} (x : X _⦋0⦌) := RightInitial (X := reverse X) x

section Mapping
variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A]
variable {a b : (mappingNerve (A := A) k) _⦋1⦌}

theorem under_iso (e : (under a b) _⦋1⦌)
    (h : IsIso (classOf (mappingNerve (A := A) k) ((target a b).app _ e))) :
    IsIso (classOf (under a b) e) ∧
    (RightInitial ((under a b).δ 1 e) ↔ RightInitial ((under a b).δ 0 e)) := by
  letI : SSet.Quasicategory (mappingNerve (A := A) k) := mappingNerve_quasicategory k
  exact under_transfer e (ConeRotation.nerve_witness k _ h)

theorem over_iso (e : (over a b) _⦋1⦌)
    (h : IsIso (classOf (mappingNerve (A := A) k) ((source a b).app _ e))) :
    IsIso (classOf (over a b) e) ∧
    (IsFinalVertex ((over a b).δ 1 e) ↔
     IsFinalVertex ((over a b).δ 0 e)) := by
  letI : SSet.Quasicategory (mappingNerve (A := A) k) := mappingNerve_quasicategory k
  exact over_transfer (S := mappingNerve (A := A) k) (f := a) (g := b) e (ConeRotation.nerve_witness k _ h)

theorem under_criterion (e : (under a b) _⦋1⦌) (h : RightInitial ((under a b).δ 1 e)) :
    RightInitial ((under a b).δ 0 e) ↔ IsIso (classOf (mappingNerve (A := A) k) ((target a b).app _ e)) :=
  ⟨fun r => iso_map _ _ (between_initial e h r),fun r => (under_iso k e r).2.mp h⟩

theorem over_criterion (e : (over a b) _⦋1⦌)
    (h : IsFinalVertex ((over a b).δ 0 e)) :
    IsFinalVertex ((over a b).δ 1 e) ↔
      IsIso (classOf (mappingNerve (A := A) k) ((source a b).app _ e)) :=
  ⟨fun r => iso_map _ _ (between_terminal e r h),fun r => (over_iso k e r).2.mpr h⟩

end Mapping
end GLCFoundations.Square
