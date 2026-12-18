import GLCWindowColimit
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Windows
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
namespace Example
open Square.Rational (N C side_faces coefficient coefficient_eq)
open FiberCone.Cospan (line z)
open CochainComplex
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem (Shape e distinct)
open Filter
local notation "tri" => Square.Rational.side

theorem target_flat : flat C := by
  intro i j
  by_cases h : i + 1 = j
  · apply mappingCone.ext_to z j (j+1) rfl
    · rw [mappingCone.d_fst_v _ _ _ _ h,zero_comp,
        show line.d j (j+1) = 0 from rfl,comp_zero,neg_zero]
    rw [mappingCone.d_snd_v _ _ _ h,zero_comp,show line.d i j = 0 from rfl,
      show z.f j = 0 from rfl,comp_zero,comp_zero,zero_add]
  exact C.shape _ _ h

/-- The sign depends on the presence of the actual idempotent arrow. -/
def sign (r : Bounds Shape) : ℚ := if label e ∈ r.2 then -1 else 1

def film : Batch (Bounds Shape) C 1 where
  val r := tri (sign r)
  front r s := by
    rw [Lifting.initial_face]
    exact (side_faces _).1.trans (side_faces _).1.symm
  last r := by
    exact congrArg (fun a => a.obj (edgePoint 1)) (side_faces (sign r)).2.1

theorem unchanged (r s : Bounds Shape) (i : Fin 3) :
    N.δ i (film.val r) = N.δ i (film.val s) := by
  fin_cases i
  · exact (side_faces _).2.1.trans (side_faces _).2.1.symm
  · exact (side_faces _).2.2.trans (side_faces _).2.2.symm
  exact (side_faces _).1.trans (side_faces _).1.symm

abbrev before : Bounds Shape := ({Shape.star},{label (𝟙 Shape.star)})
abbrev after : Bounds Shape := ({Shape.star},{label e,label (𝟙 Shape.star)})

theorem early : film.val before = tri 1 := by
  have h : label e ∉ before.2 := by
    rw [before,Finset.mem_singleton]
    intro u
    exact distinct (by cases u)
  exact congrArg (fun q => tri q) (if_neg h)

theorem late {r : Bounds Shape} (h : after ≤ r) : film.val r = tri (-1) :=
  congrArg (fun q => tri q) (if_pos (h.2 (Finset.mem_insert_self _ _)))

theorem collected : film.simplex = tri (-1) := by
  let a : Batch (Bounds Shape) C 1 := {
    val _ := tri (-1)
    front _ _ := rfl
    last _ := congrArg (fun z => z.obj (edgePoint 1)) (side_faces (-1)).2.1 }
  have h : film.simplex = N.map (𝟙 ⦋2⦌).op a.simplex := by
    apply film.reindex target_flat a
    filter_upwards [eventually_ge_atTop after] with r hr
    rw [late hr,op_id,FunctorToTypes.map_id_apply]
  have q := a.on_face (𝟙 ⦋2⦌) (tri (-1)) (by
    intro r; rw [op_id,FunctorToTypes.map_id_apply])
  exact h.trans q

end Example

end GLCFoundations.FilteredField.Windows
