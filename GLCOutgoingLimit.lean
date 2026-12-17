import GLCOutgoingChains

/-! # Ordinary limits of simplicial mapping modules in the source -/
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
variable {J : Type u} [Category.{u} J] {F : J ⥤ CochainComplex (ModuleCat.{u} k) ℤ} {c : Cocone F}

open MappingFiber

theorem maps_restrict (f : A ⟶ B) :
    (maps T).map f.op = restrict k T f := (restrict_eq k T f).symm

def chainsLimit (h : IsColimit c) : IsLimit ((chains T).mapCone c.op) := by
  apply HomologicalComplex.isLimitOfEval
  intro n
  let E := eval M (ComplexShape.down ℕ) n
  letI : ReflectsLimit ((F.op ⋙ chains T) ⋙ E) (forget M) :=
    reflectsLimit_of_reflectsIsomorphisms _ _
  apply isLimitOfReflects (forget M)
  apply Nonempty.some
  apply (Types.isLimit_iff _).mpr
  intro z hz
  obtain ⟨x,hx,ux⟩ := chain_glue T h n (fun j => z (op j))
    (fun i j f => hz f.op)
  exact ⟨x,fun j => hx j.unop,fun y hy => ux y (fun j => hy (op j))⟩

/-- The actual restriction cone is limiting, by inverse Dold–Kan. -/
def moduleLimit (h : IsColimit c) : IsLimit ((maps T).mapCone c.op) := by
  letI : (Abelian.DoldKan.Γ (A := M)).IsEquivalence :=
    inferInstanceAs (Abelian.DoldKan.equivalence (A := M)).inverse.IsEquivalence
  exact isLimitOfPreserves Abelian.DoldKan.Γ (chainsLimit T h)

abbrev simplex (A : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℕ) :=
  (mappingModule k A T) _⦋n⦌

abbrev res (f : A ⟶ B) (n : ℕ) : simplex T B n ⟶ simplex T A n :=
  (restrict k T f).app (op ⦋n⦌)

/-- Compatible n-simplices glue uniquely, with strict equalities. -/
theorem simplex_glue (h : IsColimit c) (n : ℕ) (z : ∀ j, simplex T (F.obj j) n)
    (e : ∀ i j (f : i ⟶ j), (res T (F.map f) n).hom (z j) = z i) :
    ∃! x : simplex T c.pt n, ∀ j, (res T (c.ι.app j) n).hom x = z j := by
  let E := (evaluation SimplexCategoryᵒᵖ M).obj (op ⦋n⦌)
  have l := isLimitOfPreserves (forget M) (isLimitOfPreserves E (moduleLimit T h))
  have r (i j : J) (f : i ⟶ j) :
      (((maps T).map (F.map f).op).app (op ⦋n⦌)).hom (z j) = z i := by
    rw [maps_restrict]
    exact e i j f
  obtain ⟨x,hx,ux⟩ := (Types.isLimit_iff _).mp ⟨l⟩ (fun j => z j.unop)
    (fun {_ _} f => r _ _ f.unop)
  simp only [res,← maps_restrict]
  exact ⟨x,fun j => hx (op j),fun y hy => ux y fun j => hy j.unop⟩

end Outgoing
end GLCFoundations.FieldStages
