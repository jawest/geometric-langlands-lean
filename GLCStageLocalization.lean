import GLCStageSupport
import GLCPerfTest

/-! # Coproducts and finite support in the ordinary homotopy category over a field -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FieldStages
open scoped Classical
open HomologicalComplex
variable {k : Type u} [Field k]
local notation "Ch" => SquareTotal.Ch k
local notation "c" => ComplexShape.up ℤ
abbrev Mod (k : Type u) [Field k] := ModuleCat.{u} k
local notation "M" => Mod k
local notation "q" => HomotopyCategory.quotient M c
local notation "Q" => DerivedCategory.Q (C := M)
local notation "Qh" => DerivedCategory.Qh (C := M)

variable (k) in
/-- Use the ordinary homotopy category as a small-Hom localization.
This only supplies a local instance in the proofs below. -/
def localization : HasDerivedCategory.{u} (ModuleCat.{u} k) := by
  let W := HomotopyCategory.quasiIso (ModuleCat.{u} k) c
  let L := 𝟭 (HomotopyCategory (ModuleCat.{u} k) c)
  letI : L.IsLocalization W :=
    Functor.IsLocalization.for_id W fieldHomotopyQuasiIso_le_isomorphisms
  letI : ((q) ⋙ L).IsLocalization (quasiIso M c) :=
    Functor.IsLocalization.comp q L (homotopyEquivalences M c) W (quasiIso M c)
      (fun _ _ f hf => by
        letI : QuasiIso f := hf
        exact fieldQuasiIso_homotopyCategory_isIso f)
      (homotopyEquivalences_le_quasiIso M c)
      (HomotopyCategory.quasiIso_eq_quasiIso_map_quotient M c).le
  exact MorphismProperty.HasLocalization.mk (HomotopyCategory.quotient (ModuleCat.{u} k) c ⋙ L)

theorem quotient_sums (J : Type u) : PreservesColimitsOfShape (Discrete J) q := by
  letI := localization k
  letI := fieldQh_isEquivalence (k := k)
  letI : PreservesColimitsOfShape (Discrete J) Q := derivedQ_preservesCoproducts
  letI : PreservesColimitsOfShape (Discrete J) ((q) ⋙ Qh) :=
    preservesColimitsOfShape_of_natIso (DerivedCategory.quotientCompQhIso M).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves q Qh

theorem support (J : Type u) {A : CochainComplex (ModuleCat.{u} k) ℤ}
    (a : PerfectNerve.Good A) : CoproductFiniteSupport J ((q).obj A) := by
  letI := localization k
  letI := fieldQh_isEquivalence (k := k)
  let e := (DerivedCategory.quotientCompQhIso M).app A
  have p : FieldPerfect ((Qh).obj ((q).obj A)) :=
    fieldPerfect_of_retract e.hom e.inv e.hom_inv_id ((PerfectNerve.derived A).mp a)
  intro F t ht f
  obtain ⟨s,g,r⟩ := fieldPerfect_finiteSupport J _ p (image Qh t)
    (imageColimit Qh ht) ((Qh).map f)
  refine ⟨s,fun j => (Qh).preimage (g j),?_⟩
  apply (Qh).map_injective
  rw [Functor.map_sum]
  simp only [Functor.map_comp,Functor.map_preimage]
  exact r

end GLCFoundations.FieldStages
