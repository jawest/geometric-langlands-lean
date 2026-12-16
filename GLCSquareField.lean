import GLCSquareCriterion
import GLCFieldDgLocalization
import GLCDgConeContractibility

/-! # Testing the actual apex chain map over a field -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite Simplicial
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.Square
open Cylinder CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under CoherentNerve.Reflection
open HomologicalComplex
variable (k : Type u) [Field k]
local instance : SimplicialCategory (CochainComplex (ModuleCat.{u} k) ℤ) :=
  mappingSimplicialCategory k

abbrev FieldNerve := mappingNerve (A := ModuleCat.{u} k) k

theorem apex_quasiIso (a : (FieldNerve k) _⦋1⦌) :
    IsIso (classOf (FieldNerve k) a) ↔
      QuasiIso (CoherentNerve.arrow (C := CochainComplex (ModuleCat.{u} k) ℤ) a) := by
  obtain ⟨X,Y,f,rfl⟩ : ∃ (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (f : X ⟶ Y), edge f = a :=
    ⟨_,_,_,edge_arrow a⟩
  rw [arrow_edge]
  refine (ConeRotation.gen_iff (X := FieldNerve k) (qedge f)).trans ?_
  haveI := reflectsIsomorphisms_of_full_and_faithful (mappingHo (A := ModuleCat.{u} k) k)
  change IsIso (gen f) ↔ QuasiIso f
  rw [← isIso_iff_of_reflects_iso (gen f) (mappingHo (A := ModuleCat.{u} k) k),mappingHo_gen]
  refine ⟨fun h => ?_,fun _ => fieldQuasiIso_homotopyCategory_isIso f⟩
  exact inferInstanceAs (QuasiIso (homotopyEquivOfIsIsoQuotientMap f h).hom)

variable {Q R : Diagram (FieldNerve k)} {a b : (FieldNerve k) _⦋3⦌}

theorem field_pushout_test (h : Post Q R a b) (q : IsPushout Q) :
    IsPushout R ↔ QuasiIso (CoherentNerve.arrow (C := CochainComplex (ModuleCat.{u} k) ℤ)
      (tip a)) :=
  (pushout_test k h q).trans (apex_quasiIso k _)

theorem field_pullback_test (h : Pre Q R a b) (r : IsPullback R) :
    IsPullback Q ↔ QuasiIso (CoherentNerve.arrow (C := CochainComplex (ModuleCat.{u} k) ℤ)
      (root a)) :=
  (pullback_test k h r).trans (apex_quasiIso k _)

end GLCFoundations.Square
