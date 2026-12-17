import GLCStagePresentation

/-! # The exact obstruction to a strict colimit on the original complex -/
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
local notation "M" => Mod k
local notation "q" => HomotopyCategory.quotient M c
local notation "Q" => DerivedCategory.Q (C := M)
local notation "Qh" => DerivedCategory.Qh (C := M)
variable (X : CochainComplex (ModuleCat.{u} k) ℤ)

def Flat (X : CochainComplex (ModuleCat.{u} k) ℤ) : Prop := ∀ i j, X.d i j = 0

theorem rigid {A B : CochainComplex (ModuleCat.{u} k) ℤ} (a : Flat A) (b : Flat B)
    {f g : A ⟶ B} (h : Homotopy f g) : f = g := by
  apply HomologicalComplex.Hom.ext
  funext i
  have e := h.comm i
  change f.f i = A.d i _ ≫ _ + _ ≫ B.d _ i + g.f i at e
  rw [a,b,zero_comp,comp_zero,zero_add,zero_add] at e
  exact e

theorem strict_iff : Nonempty (IsColimit (comparison X)) ↔ Flat X := by
  let u := fieldCohomologyModelMap X
  let v := fieldCohomologyModelProjection X
  have l : u ≫ v = 𝟙 _ := fieldCohomologyModelMap_projection X
  constructor
  · rintro ⟨h⟩
    have r : v ≫ u = 𝟙 X := by
      apply h.hom_ext
      intro s
      change (((splitCocone X).ι.app s ≫ u) ≫ v ≫ u) = _ ≫ 𝟙 X
      rw [assoc,← assoc u,l,id_comp,comp_id]
      rfl
    intro i j
    have w := u.comm i j
    change u.f i ≫ X.d i j = 0 ≫ _ at w
    rw [zero_comp] at w
    have t : v.f i ≫ u.f i = 𝟙 (X.X i) := congrArg (fun f : X ⟶ X => f.f i) r
    rw [← id_comp (X.d i j),← t,assoc,w,comp_zero]
  intro h
  exact ⟨(strictColimit X).ofIsoColimit
    (Cocones.ext (show (splitCocone X).pt ≅ X from ⟨u,v,l,
      (rigid h h (fieldCohomologyModelHomotopy X)).symm⟩) (fun _ => rfl))⟩

theorem stages_flat (s : Finset (vectors X)) : Flat ((stages X).obj s) := by
  let a := (splitCocone X).ι.app s
  let b := retract _ (fieldBasisCofanIsColimit (basis X)) s
  have r : a ≫ b = 𝟙 _ := split _ (fieldBasisCofanIsColimit (basis X)) _
  intro i j
  have e := a.comm i j
  change a.f i ≫ 0 = _ at e
  have t : a.f j ≫ b.f j = 𝟙 _ := congrArg (fun f => HomologicalComplex.Hom.f f j) r
  rw [← comp_id (((stages X).obj s).d i j),← t,← assoc,← e,comp_zero,zero_comp]

end GLCFoundations.FieldStages
