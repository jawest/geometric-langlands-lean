import GLCSignedSpanInitial
import GLCSignedCospanTerminal
import GLCSignedCospanBoundary

/-!
# Two simultaneous tests on an arbitrary coherent square of field complexes

The source and target comparison maps come from different pairs of
tetrahedra. The two quasi-isomorphism conditions are tested independently.
-/
open CategoryTheory Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.SignedCospan
open CoherentNerve HomologicalComplex
variable (k : Type u) [Field k]
local instance : SimplicialCategory (CochainComplex (ModuleCat.{u} k) ℤ) :=
  mappingSimplicialCategory k

theorem field_tests (Q : Square.Diagram (Square.FieldNerve k)) :
    ∃ (X A B Y : CochainComplex (ModuleCat.{u} k) ℤ)
      (f : X ⟶ A) (g : X ⟶ B) (i : A ⟶ Y) (j : B ⟶ Y)
      (a b c d : (Square.FieldNerve k) _⦋3⦌),
      Square.Starts Q (edge f) (edge g) ∧ Square.Ends Q (edge i) (edge j) ∧
      Square.Post (SignedSpan.reference k f g) Q a b ∧
      Square.Pre Q (reference k i j) c d ∧
      (Square.IsPushout Q ↔ QuasiIso (CoherentNerve.arrow
        (C := CochainComplex (ModuleCat.{u} k) ℤ) (Square.tip a))) ∧
      (Square.IsPullback Q ↔ QuasiIso (CoherentNerve.arrow
        (C := CochainComplex (ModuleCat.{u} k) ℤ) (Square.root c))) := by
  obtain ⟨X,A,B,Y,f,g,i,j,s,t⟩ := boundary (C := CochainComplex (ModuleCat.{u} k) ℤ) Q
  obtain ⟨a,b,h⟩ := Square.post_exists (SignedSpan.starts k f g) s (SignedSpan.pushout k f g)
  obtain ⟨c,d,e⟩ := Square.pre_exists t (ends k i j) (pullback k i j)
  exact ⟨X,A,B,Y,f,g,i,j,a,b,c,d,s,t,h,e,
    Square.field_pushout_test k h (SignedSpan.pushout k f g),
    Square.field_pullback_test k e (pullback k i j)⟩

end GLCFoundations.SignedCospan
