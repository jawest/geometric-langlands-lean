import GLCSimplexStageTest

/-! # Strict descent of graded maps out of an ordinary colimit -/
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

abbrev pull (f : A ⟶ B) {d : ℤ} (z : Cochain B T d) : Cochain A T d :=
  (Cochain.ofHom f).comp z (zero_add d)

theorem graded_ext (h : IsColimit c) {d : ℤ} {x y : Cochain c.pt T d}
    (e : ∀ j, pull T (c.ι.app j) x = pull T (c.ι.app j) y) : x = y := by
  apply Cochain.ext
  intro p q hpq
  apply (isColimitOfPreserves (eval M (ComplexShape.up ℤ) p) h).hom_ext
  intro j
  have r := Cochain.congr_v (e j) p q hpq
  simp only [pull,Cochain.zero_cochain_comp_v,Cochain.ofHom_v] at r
  exact r

/-- Assemble independently at each source degree by the universal
property of the colimit of the terms. No support bound is imposed. -/
theorem graded_glue (h : IsColimit c) {d : ℤ} (z : ∀ j, Cochain (F.obj j) T d)
    (e : ∀ i j (f : i ⟶ j), pull T (F.map f) (z j) = z i) :
    ∃! x : Cochain c.pt T d, ∀ j, pull T (c.ι.app j) x = z j := by
  let D (p : ℤ) := eval M (ComplexShape.up ℤ) p
  let s (p q : ℤ) (hpq : p+d=q) : Cocone (F ⋙ D p) := {
    pt := T.X q
    ι := {
      app := fun j => (z j).v p q hpq
      naturality := by
        intro i j f
        erw [Category.comp_id]
        have r := Cochain.congr_v (e i j f) p q hpq
        rw [pull,Cochain.zero_cochain_comp_v,Cochain.ofHom_v] at r
        exact r } }
  let x : Cochain c.pt T d := Cochain.mk fun p q hpq =>
    (isColimitOfPreserves (D p) h).desc (s p q hpq)
  have r (j : J) : pull T (c.ι.app j) x = z j := by
    apply Cochain.ext
    intro p q hpq
    rw [pull,Cochain.zero_cochain_comp_v,Cochain.ofHom_v]
    exact (isColimitOfPreserves (D p) h).fac (s p q hpq) j
  exact ⟨x,r,fun y hy => graded_ext T h fun j => (hy j).trans (r j).symm⟩

/-- Closedness glues across a jointly epimorphic family. -/
theorem glue_closed (h : IsColimit c) (x : Cochain c.pt T 0)
    (e : ∀ j, δ 0 1 (pull T (c.ι.app j) x) = 0) : δ 0 1 x = 0 := by
  apply graded_ext T h
  intro j
  rw [pull,pull,Cochain.comp_zero,← δ_ofHom_comp]
  exact e j

end Outgoing
end GLCFoundations.FieldStages
