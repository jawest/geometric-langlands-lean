import GLCWindowCover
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
open CoherentNerve CoherentNerve.Corner CoherentNerve.Cocones Filter
variable {K : SSet.{u+1}} {d : K ⟶ ambient k} {a b : ConeData d 0}

namespace Local
variable [SemilatticeSup I] [Nonempty I] {W : I → K.Subcomplex}
  (c : Local W a b T) (hw : Monotone W) (ht : flat T)

def glue : ConeData d 1 where
  tip := edge (𝟙 T)
  cells := {
    app _ x := (c.batch x).simplex
    naturality := by
      intro t s θ
      funext x
      apply (c.batch (K.map θ x)).reindex ht (c.batch x) (both (Right.arr θ.unop) (𝟙 ⦋1⦌))
      obtain ⟨i,h⟩ := c.covers t x
      filter_upwards [eventually_ge_atTop i] with j hj
      have p := hw hj t h
      change c.cell (K.map θ x) j = (mixed (ambient k) 1).map θ (c.cell x j)
      rw [c.cell_eq x j p,c.cell_eq _ j ((W j).map θ p)]
      exact congrFun ((c.step j).cells.naturality θ) ⟨x,p⟩ }
  base := by
    apply NatTrans.ext
    funext t x
    exact (c.batch x).on_face (front t.unop.len 1) (d.app t x) (fun r =>
      congrFun (NatTrans.congr_app (c.step (c.choose x r).val).base t)
        ⟨x,(c.choose x r).property⟩)
  tail := by
    apply NatTrans.ext
    funext t x
    exact (c.batch x).on_face (back t.unop.len 1) _ (c.tail x)

theorem glued_face (i : Fin 2) :
    (under d).δ i (c.glue hw ht) = if i = 1 then a else b := by
  apply ConeData.ext
  · let r := Classical.arbitrary I
    change (ambient k).δ i (edge (𝟙 T)) = _
    rw [← c.tip r]
    fin_cases i
    · exact congrArg ConeData.tip (c.right r)
    exact congrArg ConeData.tip (c.left r)
  apply NatTrans.ext
  funext t x
  exact (c.batch x).on_face (side t.unop.len i) _ (fun r => c.face x r i)

include c hw ht in
/-- No compatibility of the chosen edges on overlaps is required.
Their full endpoints, including the mixed cells, must be prescribed. -/
theorem global_edge :
    ∃ u : ConeData d 1, (under d).δ 1 u = a ∧ (under d).δ 0 u = b ∧
        u.tip = edge (𝟙 T) :=
  ⟨c.glue hw ht,c.glued_face hw ht 1,c.glued_face hw ht 0,rfl⟩
end Local

end GLCFoundations.FilteredField.Windows
