import GLCSubstageRead
import GLCSubstageUnion
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex
open scoped Classical
open FieldStages.Weights (Ch)
variable {k : Type u} [Field k] {X Y A : Ch k}
open FieldStages.Mapping (chains maps maps_push level)
open CochainComplex.HomComplex TruncatedHom ConnectiveFiber ComplexShape
open Simplicial Opposite

variable (X)

theorem chain_inj (A : Ch k) (n : ℕ) (S : Stage X) :
    Function.Injective (((chains A).map (inc S)).f n).hom := by
  let L := linearHomComplex k A (obj S)
  let K := linearHomComplex k A X
  let f := postcompose (R := k) (F := A) (inc S)
  intro x y e
  have q := congrArg (read K n).hom e
  change ((tr.map f).f n ≫ read K n).hom x = ((tr.map f).f n ≫ read K n).hom y at q
  rw [read_map] at q
  exact ((ModuleCat.mono_iff_injective (read L n)).mp inferInstance)
    (cochain_inj (A := A) S _ q)

/-- Use injectivity one degree above the truncation boundary to
recover the cycle condition on the lift. No retraction of S is used. -/
theorem chain_factor (a : BoundedFiniteFieldGrading A.X) (n : ℕ)
    (x : ((chains A).obj X).X n) :
    ∃ S : Stage X, ∃ y, (((chains A).map (inc S)).f n).hom y = x := by
  let K := linearHomComplex k A X
  obtain ⟨S,z,h⟩ := cochain_factor a (d := -(n : ℤ)) ((read K n).hom x)
  let L := linearHomComplex k A (obj S)
  let f := postcompose (R := k) (F := A) (inc S)
  have hz : -(n : ℤ) = 0 → (L.d (-(n : ℤ)) 1).hom z = 0 := by
    intro e
    obtain rfl : n = 0 := by omega
    apply cochain_inj (A := A) S 1
    rw [map_zero]
    change (L.d 0 1 ≫ f.f 1).hom z = 0
    rw [← f.comm]
    change (K.d 0 1).hom ((f.f 0).hom z) = 0
    rw [show (f.f 0).hom z = (read K 0).hom x from h]
    change (read K 0 ≫ K.d 0 1).hom x = 0
    rw [read_closed]; rfl
  obtain ⟨y,g⟩ := read_lift L n z hz
  refine ⟨S,y,?_⟩
  apply (ModuleCat.mono_iff_injective (read K n)).mp inferInstance
  change ((tr.map f).f n ≫ read K n).hom y = _
  rw [read_map]
  exact (congrArg (f.f _).hom g).trans h

def chainsColimit (a : BoundedFiniteFieldGrading A.X) :
    IsColimit ((chains A).mapCocone (cocone X)) := by
  apply HomologicalComplex.isColimitOfEval
  intro n
  letI := Stage.filtered X
  let E := eval (ModuleCat.{u} k) (ComplexShape.down ℕ) n
  letI : ReflectsColimit ((diagram X ⋙ chains A) ⋙ E) (forget (ModuleCat.{u} k)) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects (forget (ModuleCat.{u} k))
  exact (type_colimit X (chains A ⋙ E ⋙ forget (ModuleCat.{u} k))
    (chain_inj X A n) (chain_factor X a n)).some

end GLCFoundations.FiniteSubcomplex
