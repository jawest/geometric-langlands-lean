import GLCSpaceBridgePositive
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.SpaceBridge
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem
open Spaces (Kan)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}

open Moore MonoidalCategory SimplicialModule
variable {M : SimplicialObject (ModuleCat.{u} k)}
abbrev unitEdge : (Δ[1] : SSet.{u}) _⦋1⦌ := ULift.up (𝟙 ⦋1⦌)
abbrev endEdge (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋1⦌ := ULift.up (SimplexCategory.const _ _ i)

/-- One homotopy square, with both vertical sides the zero edge.
The four sides are specified by their representing simplices. -/
def Based (x y : basedEdges M) : Prop :=
  ∃ H : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ underlying M,
    H.app (op ⦋1⦌) (unitEdge,endEdge 0) = x.val ∧
    H.app (op ⦋1⦌) (unitEdge,endEdge 1) = y.val ∧
    H.app (op ⦋1⦌) (endEdge 0,unitEdge) = (0 : M _⦋1⦌) ∧
    H.app (op ⦋1⦌) (endEdge 1,unitEdge) = (0 : M _⦋1⦌)

theorem square_invariant {x y : basedEdges M} (h : Based x y) :
    edgeClass M x = edgeClass M y := by
  obtain ⟨H,l,r,s,t⟩ := h
  let u (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋2⦌ := ULift.up (SimplexCategory.σ i)
  let a : M _⦋2⦌ := H.app _ (u 0,u 1)
  let b : M _⦋2⦌ := H.app _ (u 1,u 0)
  have d (i j : Fin 2) (v : Fin 3) :
      (M.δ v).hom (H.app _ (u i,u j)) = H.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).δ v (u i),(Δ[1] : SSet.{u}).δ v (u j)) :=
    (congrFun (H.naturality (SimplexCategory.δ v).op) (u i,u j)).symm
  have e (i : Fin 2) (v : Fin 3) (w : (Δ[1] : SSet.{u}) _⦋1⦌)
      (h : ∀ j, ((Δ[1] : SSet.{u}).δ v (u i)).down.toOrderHom j = w.down.toOrderHom j) :
      (Δ[1] : SSet.{u}).δ v (u i) = w := ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))
  have e0 : (Δ[1] : SSet.{u}).δ 0 (u 0) = unitEdge := e _ _ _ (by intro j;fin_cases j <;> rfl)
  have e1 : (Δ[1] : SSet.{u}).δ 0 (u 1) = endEdge 1 := e _ _ _ (by intro j;fin_cases j <;> rfl)
  have e2 : (Δ[1] : SSet.{u}).δ 1 (u 0) = unitEdge := e _ _ _ (by intro j;fin_cases j <;> rfl)
  have e3 : (Δ[1] : SSet.{u}).δ 1 (u 1) = unitEdge := e _ _ _ (by intro j;fin_cases j <;> rfl)
  have e4 : (Δ[1] : SSet.{u}).δ 2 (u 0) = endEdge 0 := e _ _ _ (by intro j;fin_cases j <;> rfl)
  have e5 : (Δ[1] : SSet.{u}).δ 2 (u 1) = unitEdge := e _ _ _ (by intro j;fin_cases j <;> rfl)
  have v : (M.δ (0 : Fin 3)).hom ((M.σ 1).hom x.val) = 0 := by
    change (M.σ 1 ≫ M.δ (0 : Fin 3)).hom x.val = _
    rw [show M.σ 1 ≫ M.δ (0 : Fin 3) = M.δ 0 ≫ M.σ 0 from M.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)]
    change (M.σ 0).hom ((M.δ 0).hom x.val) = _
    rw [show (M.δ 0).hom x.val = 0 from x.property.1,map_zero]
  symm
  apply (edgeClass_eq_iff_triangle M y x).mpr
  refine ⟨a - b + (M.σ 1).hom x.val,?_,?_,?_⟩
  · rw [map_add,map_sub,v,add_zero]
    unfold a b
    rw [d,d,e0,e1,r,t,sub_zero]
  · rw [map_add,map_sub]
    unfold a b
    rw [d,d,e2,e3,sub_self,zero_add]
    exact congrArg (fun f => ModuleCat.Hom.hom f x.val) (M.δ_comp_σ_self (i := (1 : Fin 2)))
  rw [map_add,map_sub]
  unfold a b
  rw [d,d,e4,e5,s,l,zero_sub]
  exact (congrArg (fun f => -x.val + ModuleCat.Hom.hom f x.val)
    (M.δ_comp_σ_succ (i := (1 : Fin 2)))).trans (neg_add_cancel _)

end GLCFoundations.FilteredField.SpaceBridge
