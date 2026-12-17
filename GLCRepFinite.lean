import GLCRepColimit
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Presentation
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule PathExtension EndpointPath
open Cocones.Assembly Transport
variable {k : Type u} [Field k] (X : Ch k) {A B : Ch k} {m n : ℕ} {t s : SimplexCategoryᵒᵖ}

/-! # Finiteness of the mixed path cubes in a right mapping simplex -/

def pathFinite (l : ℕ) : Fintype (SimplicialThickening (V.{u} l)) :=
  inferInstanceAs (Fintype (V.{u} l))

attribute [local instance] pathFinite

def size (i : V.{u} n) (a : (Right.leg i) _⦋m⦌) : ⦋m⦌ ⟶ ⦋Fintype.card (SimplicialThickening (V.{u} (n+1)))⦌ :=
  SimplexCategory.Hom.mk {
    toFun r := ⟨(a.obj r).I.toFinset.card,Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
    monotone' := by
      intro r s h
      change (a.obj r).I.toFinset.card ≤ (a.obj s).I.toFinset.card
      apply Finset.card_le_card
      exact Set.toFinset_mono (a.map (homOfLE h)).1.1 }

theorem size_detect (i : V.{u} n) (a : (Right.leg i) _⦋m⦌) (r s : Fin (m+1))
    (e : (size i a).toOrderHom r = (size i a).toOrderHom s) :
    (a.obj r).I = (a.obj s).I := by
  have p : (a.obj r).I.toFinset.card = (a.obj s).I.toFinset.card := congrArg Fin.val e
  have h (x y : Fin (m+1)) (l : x ≤ y)
      (u : (a.obj x).I.toFinset.card = (a.obj y).I.toFinset.card) :
      (a.obj x).I = (a.obj y).I := by
    have w := Finset.eq_of_subset_of_card_le
      (Set.toFinset_mono (a.map (homOfLE l)).1.1) u.ge
    simpa using congrArg (fun v : Finset (SimplicialThickening (V.{u} (n+1))) => (↑v : Set (SimplicialThickening (V.{u} (n+1))))) w
  exact (le_total r s).elim (fun l => h _ _ l p) (fun l => (h _ _ l p.symm).symm)

theorem bounded (i : V.{u} n) (a : (Right.leg i).nonDegenerate m) :
    m ≤ Fintype.card (SimplicialThickening (V.{u} (n+1))) := by
  have h : Function.Injective (size i a.val).toOrderHom := by
    cases m with
    | zero => exact fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _
    | succ m =>
      apply Classical.byContradiction
      intro g
      obtain ⟨j,f,e⟩ := SimplexCategory.eq_σ_comp_of_not_injective (size i a.val) g
      let K := Right.leg i
      have q : a.val = K.σ j (K.δ j.castSucc a.val) := by
        apply flags_ext
        intro r
        apply size_detect
        change (size i a.val).toOrderHom r =
          (SimplexCategory.σ j ≫ SimplexCategory.δ j.castSucc ≫ size i a.val).toOrderHom r
        rw [e,← Category.assoc (SimplexCategory.δ _),SimplexCategory.δ_comp_σ_self,Category.id_comp]
      exact a.property (q.symm ▸ K.σ_mem_degenerate j (K.δ j.castSucc a.val))
  have g := Fintype.card_le_of_injective _ h
  simp only [Fintype.card_fin] at g
  exact Nat.le_of_succ_le_succ g

theorem finite_cube (i : V.{u} n) : Finite (Σ m, (Right.leg i).nonDegenerate m) := by
  letI aux (m : ℕ) : Finite ((Right.leg i).nonDegenerate m) :=
    Finite.of_injective (fun a r => (a.val.obj r).I) (fun _ _ e => Subtype.ext (flags_ext (congrFun e)))
  let N := Fintype.card (SimplicialThickening (V.{u} (n+1)))
  exact Finite.of_surjective (fun x : Σ m : Fin (N+1), (Right.leg i).nonDegenerate m.val =>
    (⟨x.1.val,x.2⟩ : Σ m, (Right.leg i).nonDegenerate m))
    (fun ⟨m,a⟩ => ⟨⟨⟨m,Nat.lt_succ_of_le (bounded i a)⟩,a⟩,rfl⟩)

end GLCFoundations.FieldStages.Weights.Presentation
