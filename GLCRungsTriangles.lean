import GLCRungsMarks
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.Rungs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FilteredField
open FieldStages.Weights.Telescope (naturals inclusion generator spine_ext assemble_gen)
variable {K S : SSet.{u+1}} {n m l : ℕ}

namespace Example

def token (r : ℕ) : marks _⦋2⦌ := ULift.up fun f => if f = 𝟙 _ then r else 0

theorem read (r : ℕ) : (token r).down (𝟙 _) = r := if_pos rfl

theorem empty_edge (r : ℕ) (i : Fin 3) :
    marks.δ i (token r) = ULift.up (fun _ => 0) := by
  apply ULift.ext
  funext f
  apply if_neg
  intro h
  have e : Mono f := mono_of_mono_fac (show f ≫ SimplexCategory.δ i = 𝟙 _ from h)
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (SimplexCategory.len_le_of_mono e)

theorem nondegenerate (r : ℕ) (h : r ≠ 0) : token r ∈ marks.nonDegenerate 2 := by
  intro e
  change token r ∈ marks.degenerate (1+1) at e
  rw [marks.degenerate_eq_iUnion_range_σ] at e
  obtain ⟨i,x,b⟩ := Set.mem_iUnion.mp e
  have k : x = marks.δ i.castSucc (token r) := by
    rw [← b]
    exact (congrFun (marks.δ_comp_σ_self (i:=i)) x).symm
  rw [k,empty_edge] at b
  apply h
  rw [← read r,← b]
  rfl

theorem distinct : token 1 ≠ token 2 := by
  intro e
  have h := read 1
  rw [e,read] at h
  exact (by decide : (2 : ℕ) ≠ 1) h

theorem thin_triangles {C : Type 1} [SmallCategory C]
    {a b : (CategoryTheory.nerve C) _⦋2⦌}
    (l : (CategoryTheory.nerve C).δ 2 a = (CategoryTheory.nerve C).δ 2 b)
    (r : (CategoryTheory.nerve C).δ 0 a = (CategoryTheory.nerve C).δ 0 b) : a = b := by
  have obj (x y : (CategoryTheory.nerve C) _⦋1⦌) (e : x = y) (i : Fin 2) :
      x.obj i = y.obj i := congrArg (fun t : ComposableArrows C 1 => t.obj i) e
  refine ComposableArrows.ext₂ (obj _ _ l 0) (obj _ _ l 1) (obj _ _ r 1) ?_ ?_
  · exact ChartColimit.conjugate (D:=Fin 2) l
      (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) (obj _ _ l 0) (obj _ _ l 1)
  exact ChartColimit.conjugate (D:=Fin 2) r
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) (obj _ _ l 1) (obj _ _ r 1)

theorem not_ordinary (C : Type 1) [SmallCategory C] :
    ¬ Nonempty (marks ≅ CategoryTheory.nerve C) := by
  rintro ⟨p⟩
  have d (i : Fin 3) : (CategoryTheory.nerve C).δ i (p.hom.app _ (token 1)) =
      (CategoryTheory.nerve C).δ i (p.hom.app _ (token 2)) := by
    change (CategoryTheory.nerve C).map _ _ = (CategoryTheory.nerve C).map _ _
    rw [← FunctorToTypes.naturality,← FunctorToTypes.naturality]
    exact congrArg (p.hom.app _) ((empty_edge 1 i).trans (empty_edge 2 i).symm)
  exact distinct ((mono_iff_injective (p.hom.app _)).mp inferInstance
    (thin_triangles (d 2) (d 0)))

end Example

end GLCFoundations.Rungs
