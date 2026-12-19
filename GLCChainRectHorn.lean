import GLCChainRectGap
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChainRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open FieldStages.Weights.Telescope.Ordinal
open FieldStages.Weights.Telescope (naturals)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}} {A B U : Finset ℕ} {p j q w : ℕ}

open CoherentNerve.Span.Under
variable {F : Family S} {i : Fin (n+3)}
namespace Gap
variable (g : Gap F A p) (d : Pivot F A p) (c : Cell (n+2))
  (supp : c.support = insert p g.U) (pos : c.y.down.obj i = p)

include g d supp pos in
theorem kept (j : Fin (n+3)) (ne : j ≠ i) :
    F.dom (nodes (naturals.δ j c.y)) := by
  have sub : nodes (naturals.δ j c.y) ⊆ c.support := monotone_nodes c.y _
  have sa : c.support ⊆ A := supp ▸ Finset.insert_subset d.mem g.sub
  apply g.small (sub.trans sa)
  apply Finset.card_lt_card
  refine ⟨Finset.insert_subset (Finset.mem_insert_self _ _) (supp ▸ sub),fun h => ?_⟩
  have u : c.y.down.obj j ∈ insert p g.U := by
    rw [← supp,Cell.support,mem_nodes];exact ⟨j,rfl⟩
  have v := (Finset.mem_insert.mp (h u)).resolve_left (fun e => ne (c.inc.injective (e.trans pos.symm)))
  obtain ⟨k,b⟩ := (mem_nodes _ _).mp v
  exact Fin.succAbove_ne j k (c.inc.injective b)

def fan (old : ∀ j, j ≠ i → F.dom (nodes (naturals.δ j c.y))) : Fan S i where
  face j h := F.val _ (old j h)
  overlap a b h ha hb := by
    refine (F.nat (SimplexCategory.δ a).op _ (old _ hb)).symm.trans ?_
    refine Eq.trans ?_ (F.nat (SimplexCategory.δ b).op _ (old _ ha))
    exact F.val_eq _ _ (naturals.δ_comp_δ_apply h c.y)

include g d supp pos in
theorem avoid (θ : t.unop ⟶ ⦋n+2⦌) (h : F.dom (nodes (naturals.map θ.op c.y))) :
    ∃ j, j ≠ i ∧ ∀ k, θ.toOrderHom k ≠ j := by
  by_contra! q
  have sub : c.support ⊆ A := supp ▸ Finset.insert_subset d.mem g.sub
  apply g.out
  apply F.down (d.closed ((monotone_nodes c.y θ.op).trans sub) h)
  intro a ha
  have mem : a ∈ c.support := supp ▸ Finset.mem_insert_of_mem ha
  obtain ⟨j,rfl⟩ := (mem_nodes _ _).mp mem
  by_cases e : j = i
  · exact Finset.mem_insert.mpr (.inl (e ▸ pos))
  have z : ∃ k, θ.toOrderHom k = j := by
    by_contra hh
    exact q ⟨j,e,fun k b => hh ⟨k,b⟩⟩
  obtain ⟨k,b⟩ := z
  exact Finset.mem_insert_of_mem ((mem_nodes _ _).mpr ⟨k,congrArg c.y.down.obj b⟩)

include g d supp pos in
theorem append [SSet.Quasicategory S] (hi : 0 < i) (hn : i < Fin.last (n+2)) :
    ∃ z : S _⦋n+2⦌, F.Agree (c.diagram z) := by
  let v := fan c (g.kept d c supp pos)
  obtain ⟨z,hz⟩ := v.fill hi hn
  refine ⟨z,?_⟩
  intro t x h a
  obtain ⟨θ,rfl⟩ := c.cover x a
  obtain ⟨j,ne,u⟩ := g.avoid d c supp pos θ h
  let f := SimplexCategory.factor_δ (Right.arr θ) j
  have e : f ≫ SimplexCategory.δ j = θ := SimplexCategory.factor_δ_spec (Right.arr θ) j u
  have old := g.kept d c supp pos j ne
  refine (F.val_eq h (F.down old (monotone_nodes _ f.op)) ?_).trans
    ((F.nat f.op _ old).trans ((congrArg (S.map f.op) (hz j ne).symm).trans ?_))
  · change naturals.map _ c.y = naturals.map _ (naturals.map (SimplexCategory.δ j).op c.y)
    rw [← FunctorToTypes.map_comp_apply,← op_comp,e]
  refine Eq.trans ?_ (c.value z a θ rfl).symm
  change S.map _ (S.map (SimplexCategory.δ j).op z) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp,e]

end Gap

end GLCFoundations.ChainRect
