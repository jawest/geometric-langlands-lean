import GLCApexLiftStrict
import GLCApexLiftReturn

/-! # Lift the reflected prism with both endpoints prescribed -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Transport
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule

variable {k : Type u} [Field k] (T X : Ch k) {m n p q : ℕ} {t s : SimplexCategoryᵒᵖ}
open Cocones.Assembly PathExtension EndpointPath
abbrev joinMap := encode T X ≫ (Cylinder.fiber (Cylinder.out (base X)) (point T)).ι ≫ extendSlice X

def incl : fiber T X ⟶ full X where
  app _ z := z.val
  naturality _ _ _ := rfl

abbrev direct := strictFamily T X ≫ incl T X
theorem join_out : joinMap T X ≫ Cylinder.out (root X) = direct T X := by
  rw [direct,← strict_eval,Category.assoc];rfl
theorem join_project : joinMap T X ≫ projectSlice X =
    encode T X ≫ (Cylinder.fiber (Cylinder.out (base X)) (point T)).ι := by
  rw [joinMap,Category.assoc,Category.assoc,splitSlice,Category.comp_id]

variable {B : SSet.{u+1}} (a : B ⟶ Slice (root X))
  (z : B ⟶ Sweep.maps T X)
open Span.Under (D)

theorem joins (c : B ⟶ fiber T X) (hc : a ≫ Cylinder.out (root X) = c ≫ incl T X) :
    ∃ (z : B ⟶ Sweep.maps T X) (f : B ⊗ I ⟶ Slice (root X)) (w : B ⊗ I ⟶ fiber T X),
      endpoint _ 0 ≫ f = a ∧ endpoint _ 1 ≫ f = z ≫ joinMap T X ∧
      f ≫ Cylinder.out (root X) = w ≫ incl T X := by
  let m : B ⟶ LMap T X := Cylinder.inside (a ≫ projectSlice X) (fun t x => by
    change (proj X).app t ((a ≫ Cylinder.out (root X)).app t x) = _
    rw [hc];exact (c.app t x).property)
  let z := m ≫ decode T X
  let b := (m ▷ I) ≫ shrink T X ≫ (Cylinder.fiber (Cylinder.out (base X)) (point T)).ι
  let g : Fin 2 → (B ⟶ Slice (root X)) := Fin.cases a (fun _ => z ≫ joinMap T X)
  have e (j : Fin 2) : g j ≫ projectSlice X = endpoint B j ≫ b := by
    unfold b
    rw [← Category.assoc,show endpoint B j ≫ (m ▷ I) = m ≫ endpoint _ j from rfl,Category.assoc,
      ← Category.assoc (endpoint _ _)]
    fin_cases j
    · erw [shrink_zero,Category.id_comp];rfl
    change (z ≫ joinMap T X) ≫ _ = _
    erw [shrink_one,Category.assoc,join_project]
  obtain ⟨f,hf,he⟩ := (slice_covers X).cylinder b g e
  have u (t) (x : (B ⊗ I : SSet).obj t) :
      ((f ≫ Cylinder.out (root X)).app t x).tip = peak T t.unop.len := by
    change (Cylinder.out (base X)).app t ((f ≫ projectSlice X).app t x) = _
    rw [hf]
    exact ((m ▷ I ≫ shrink T X).app t x).property
  let w : B ⊗ I ⟶ fiber T X := {
    app t x := ⟨_,u t x⟩
    naturality := fun _ _ θ => funext fun x =>
      Subtype.ext (congrFun ((f ≫ Cylinder.out (root X)).naturality θ) x) }
  exact ⟨z,f,w,he 0,he 1,rfl⟩

end GLCFoundations.FieldStages.Weights.Transport
