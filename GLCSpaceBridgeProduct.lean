import GLCSpaceBridgeImpose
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

open MonoidalCategory
variable {K L : SSet.{u}}

/-- Present a product by the simultaneous reindexings of pairs of cells. -/
abbrev Pair (K L : SSet.{u}) := Σ i : Cell K, Σ j : Cell L, Σ r : Fin (i.1+j.1+1),
  (⦋r.val⦌ ⟶ ⦋i.1⦌) × (⦋r.val⦌ ⟶ ⦋j.1⦌)

def double (w : Pair K L) : (K ⊗ L : SSet.{u}) _⦋w.2.2.1.val⦌ :=
  (K.map w.2.2.2.1.op w.1.2.val,L.map w.2.2.2.2.op w.2.1.2.val)

theorem smallProduct (a : Finite (Cell K)) (b : Finite (Cell L)) : Finite (Cell (K ⊗ L)) := by
  haveI (a b : ℕ) : Finite (⦋a⦌ ⟶ ⦋b⦌) := by
    apply Finite.of_injective (fun f : ⦋a⦌ ⟶ ⦋b⦌ => (f.toOrderHom : Fin (a+1) → Fin (b+1)))
    exact fun f g e => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ e)
  haveI : Finite (Pair K L) := by unfold Pair;infer_instance
  let q (v : Pair K L) : Σ r, (K ⊗ L : SSet.{u}) _⦋r⦌ := ⟨_,double v⟩
  let out (x : Cell (K ⊗ L)) : Σ r, (K ⊗ L : SSet.{u}) _⦋r⦌ := ⟨x.1,x.2.val⟩
  have inj : Function.Injective out := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    obtain ⟨rfl,h⟩ := Sigma.mk.inj h
    exact congrArg (Sigma.mk _) (Subtype.ext (eq_of_heq h))
  have member (x : Cell (K ⊗ L)) : out x ∈ Set.range q := by
    obtain ⟨p,⟨⟨x,y⟩,h⟩⟩ := x
    obtain ⟨n,f,_,i,rfl⟩ := K.exists_nonDegenerate x
    obtain ⟨m,g,_,j,rfl⟩ := L.exists_nonDegenerate y
    have t : p ≤ n+m := by
      obtain ⟨l,e,r,s,u,v⟩ := compress f g
      by_contra! z
      apply h
      refine ⟨l,lt_of_le_of_lt e z,s,(K.map (r ≫ f).op i.val,L.map (r ≫ g).op j.val),?_⟩
      change (K.map s.op (K.map (r ≫ f).op i.val),L.map s.op (L.map (r ≫ g).op j.val)) = _
      rw [← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,← op_comp,← op_comp,u,v]
    exact ⟨⟨⟨n,i⟩,⟨m,j⟩,⟨p,Nat.lt_succ_of_le t⟩,f,g⟩,rfl⟩
  exact Finite.of_injective (fun x => (⟨out x,member x⟩ : Set.range q))
    (fun _ _ h => inj (congrArg Subtype.val h))

theorem simplex (n : ℕ) : Finite (Cell (Δ[n] : SSet.{u})) := by
  let B := Σ m : Fin (n+1), Fin (m.val+1) → Fin (n+1)
  have bound (v : Cell (Δ[n] : SSet.{u})) : v.1 ≤ n := by
    by_contra! w
    exact v.2.property ⟨n,w,v.2.val.down,ULift.up (𝟙 ⦋n⦌),ULift.ext _ _ (comp_id _)⟩
  let g (v : Cell (Δ[n] : SSet.{u})) : B :=
    ⟨⟨v.1,Nat.lt_succ_of_le (bound v)⟩,v.2.val.down.toOrderHom⟩
  apply Finite.of_injective g
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have r : i = j := congrArg (fun u : B => u.1.val) h
  subst j
  have e := eq_of_heq (Sigma.mk.inj h).2
  exact congrArg (Sigma.mk _) (Subtype.ext (ULift.ext _ _
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ e))))

end GLCFoundations.FilteredField.SpaceBridge
