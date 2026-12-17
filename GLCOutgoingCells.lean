import GLCOutgoingProduct

/-! # The product indexed by homogeneous basis vectors, with finite restrictions -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FieldStages
open scoped Classical
open HomologicalComplex
variable {k : Type u} [Field k]
local notation "M" => Mod k
variable (T : CochainComplex (ModuleCat.{u} k) ℤ)
open Simplicial Opposite CochainComplex.HomComplex TruncatedHom ConnectiveFiber
namespace Outgoing
variable {A B : CochainComplex (ModuleCat.{u} k) ℤ}
variable (X : CochainComplex (ModuleCat.{u} k) ℤ)
open MappingFiber FiberCone

abbrev cell (j : vectors X) := fieldTerm k j.1
abbrev attach (j : vectors X) : cell X j ⟶ model X := fieldBasisLeg (basis X) j

def cellIso : mappingModule k (model X) T ≅ ∏ᶜ factors T (cell X) :=
  productIso T (P := cell X) (q := fieldBasisCofan (basis X)) (fieldBasisCofanIsColimit (basis X))

theorem cell_π (j : vectors X) :
    (cellIso T X).hom ≫ Pi.π (factors T (cell X)) j = restrict k T (attach X j) :=
  product_π T (P := cell X) (q := fieldBasisCofan (basis X)) (fieldBasisCofanIsColimit (basis X)) j

theorem cell_natural (f : T ⟶ B) :
    push k (model X) f ≫ (cellIso B X).hom =
      (cellIso T X).hom ≫ Limits.Pi.map (f := factors T (cell X)) (g := factors B (cell X))
        (fun j => push k (cell X j) f) :=
  product_natural T (P := cell X) (q := fieldBasisCofan (basis X)) (fieldBasisCofanIsColimit (basis X)) f

theorem cell_glue (n : ℕ) (z : ∀ j, simplex T (cell X j) n) :
    ∃! x : simplex T (model X) n, ∀ j, (res T (attach X j) n).hom x = z j :=
  sum_glue T (P := cell X) (q := fieldBasisCofan (basis X)) (fieldBasisCofanIsColimit (basis X)) n z

theorem restrict_comp {D : CochainComplex (ModuleCat.{u} k) ℤ} (f : A ⟶ B) (g : B ⟶ D) :
    restrict k T g ≫ restrict k T f = restrict k T (f ≫ g) := by
  rw [← maps_restrict,← maps_restrict,← maps_restrict,← (maps T).map_comp,op_comp]

theorem cell_at (s : Finset (vectors X)) (j : s) :
    restrict k T (Mapping.inc X s) ≫ restrict k T (leg (cell X) s j) =
      restrict k T (attach X j.val) := by
  rw [restrict_comp,show leg (cell X) s j ≫ Mapping.inc X s = attach X j.val from
    generator (basis X) s j]

theorem cell_at_apply (s : Finset (vectors X)) (j : s) (n : ℕ)
    (x : simplex T (model X) n) :
    (res T (leg (cell X) s j) n).hom ((res T (Mapping.inc X s) n).hom x) =
      (res T (attach X j.val) n).hom x :=
  congrArg (fun f => ModuleCat.Hom.hom f x) (NatTrans.congr_app (cell_at T X s j) (op ⦋n⦌))

/-- A stage sees exactly the cells it contains. -/
theorem agree_iff (s : Finset (vectors X)) (n : ℕ) (x y : simplex T (model X) n) :
    (res T (Mapping.inc X s) n).hom x = (res T (Mapping.inc X s) n).hom y ↔
      ∀ j : s, (res T (attach X j.val) n).hom x = (res T (attach X j.val) n).hom y := by
  constructor
  · intro e j
    rw [← cell_at_apply T X s j,← cell_at_apply T X s j,e]
  · intro e
    have l := sum_glue T (coproductIsCoproduct (family (cell X) s)) n
      (fun j : s => (res T (attach X j.val) n).hom y)
    apply l.unique
    · intro j
      exact (cell_at_apply T X s j n x).trans (e j)
    · intro j
      exact cell_at_apply T X s j n y

end Outgoing
end GLCFoundations.FieldStages
