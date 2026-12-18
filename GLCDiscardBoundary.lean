import GLCDirectTest
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Discard
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
open Direct
open scoped ZeroObject
open CategoryTheory.Category
open Cocones.Assembly PathExtension EndpointPath
variable {X Y Z : SSet.{u}} {n : ℕ} {t : SimplexCategoryᵒᵖ}

variable (w : Shell X n)

theorem compatible {j l : Fin (n+2)} {r : ℕ}
    (s t : ⦋r⦌ ⟶ ⦋n⦌) (e : s ≫ SimplexCategory.δ j = t ≫ SimplexCategory.δ l) :
    X.map s.op (w.face j) = X.map t.op (w.face l) := by
  cases n with
  | zero =>
    have a : j = l := by
      have h := congrArg (fun θ : ⦋r⦌ ⟶ ⦋1⦌ => θ.toOrderHom 0) e
      change j.succAbove (s.toOrderHom 0) = l.succAbove (t.toOrderHom 0) at h
      rw [Subsingleton.elim (α := Fin 1) (s.toOrderHom 0) 0,Subsingleton.elim (α := Fin 1) (t.toOrderHom 0) 0] at h
      fin_cases j <;> fin_cases l <;> first | rfl | contradiction
    subst l
    rw [(cancel_mono (SimplexCategory.δ j)).mp e]
  | succ n =>
    obtain ⟨i,hj,hl⟩ : ∃ i : Fin (n+3), j ≠ i ∧ l ≠ i := by
      by_cases h : j ≠ 0 ∧ l ≠ 0
      · exact ⟨0,h⟩
      by_cases g : j ≠ 1 ∧ l ≠ 1
      · exact ⟨1,g⟩
      have u : (0 : Fin (n+3)) ≠ 1 := zero_ne_one
      have a : (0 : Fin (n+3)) ≠ ⟨2,by omega⟩ := by intro e; cases e
      have b : (1 : Fin (n+3)) ≠ ⟨2,by omega⟩ := by
        intro e
        exact (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val e)
      exact ⟨⟨2,by omega⟩,by
        push_neg at h g
        constructor
        · intro e
          subst j
          exact u ((h a.symm).symm.trans (g b.symm))
        intro e
        subst l
        exact u ((not_not.mp (fun h' => a.symm (h h'))).symm.trans (not_not.mp (fun h' => b.symm (g h'))))⟩
    let v : Span.Under.Fan X i := ⟨fun j _ => w.face j,fun a b h _ _ => w.compat a b h⟩
    exact v.agree hj hl s t e

theorem factors (x : (∂Δ[n+1] : SSet.{u}).obj t) :
    ∃ j : Fin (n+2), ∃ f : ⦋t.unop.len⦌ ⟶ ⦋n⦌, f ≫ SimplexCategory.δ j = x.val.down := by
  have h : ¬ Function.Surjective x.val.down.toOrderHom := x.property
  unfold Function.Surjective at h
  push_neg at h
  obtain ⟨j,h⟩ := h
  exact ⟨j,_,SimplexCategory.factor_δ_spec _ j h⟩

def rimVal (x : (∂Δ[n+1] : SSet.{u}).obj t) : X.obj t :=
  X.map (factors x).choose_spec.choose.op (w.face (factors x).choose)

theorem rim_eq (x : (∂Δ[n+1] : SSet.{u}).obj t) {j : Fin (n+2)}
    (f : ⦋t.unop.len⦌ ⟶ ⦋n⦌) (e : f ≫ SimplexCategory.δ j = x.val.down) :
    rimVal w x = X.map f.op (w.face j) :=
  compatible w _ _ ((factors x).choose_spec.choose_spec.trans e.symm)

def wall : (∂Δ[n+1] : SSet) ⟶ X where
  app _ := rimVal w
  naturality t s θ := by
    funext x
    obtain ⟨j,f,h⟩ := factors x
    change rimVal w _ = X.map θ (rimVal w x)
    rw [rim_eq w x f h,← FunctorToTypes.map_comp_apply]
    exact rim_eq w _ (j := j) (θ.unop ≫ f) (by rw [assoc,h]; rfl)

theorem wall_matches {z : X _⦋n+1⦌} :
    w.Matches z ↔ ∀ t (x : (∂Δ[n+1] : SSet.{u}).obj t),
      (SSet.yonedaEquiv.symm z).app t x.val = (wall w).app t x := by
  constructor
  · intro h t x
    obtain ⟨j,f,e⟩ := factors x
    change X.map x.val.down.op z = rimVal w x
    rw [rim_eq w x f e,← e,op_comp,FunctorToTypes.map_comp_apply,← h j]; rfl
  intro h j
  let x : (∂Δ[n+1] : SSet.{u}) _⦋n⦌ :=
    ⟨ULift.up (SimplexCategory.δ j),fun g => by
      obtain ⟨r,e⟩ := g j
      exact Fin.succAbove_ne j r e⟩
  exact (h _ x).trans ((rim_eq w x (j := j) (𝟙 _) (id_comp _)).trans
    (FunctorToTypes.map_id_apply _ _))
end GLCFoundations.FieldStages.Weights.Discard
