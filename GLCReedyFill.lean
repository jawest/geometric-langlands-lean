import GLCReedyCompare
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
open CoherentNerve CochainComplex HomologicalComplex SimplicialModule
open scoped Classical ZeroObject

open CategoryTheory.Abelian.DoldKan (N Γ)
open MonoidalCategory PathExtension
open Cocones.Assembly
variable {k : Type u} [Field k] {X Y Z : SimplicialObject (Mod k)} {n : ℕ}

theorem start (w : Shell (underlying X) n) :
    ∃ y : X _⦋n+1⦌, ∀ j : Fin (n+1), (X.δ j.succ).hom y = w.face j.succ := by
  have h : Compatible X 0 w.face := by
    intro r j hr hj a b e
    cases n with
    | zero =>
      have eq : r = j := by omega
      subst j
      rw [(cancel_mono (SimplexCategory.δ r)).mp e]
    | succ n =>
      let z : Span.Under.Fan (underlying X) (0 : Fin (n+3)) :=
        ⟨fun j _ => w.face j,fun i j ij _ _ => w.compat i j ij⟩
      exact z.agree hr hj a b e
  exact ⟨fill X 0 w.face,fun j => fill_face X 0 _ h _ j.succ_ne_zero⟩

theorem shells (h : (N.obj X).Acyclic) (w : Shell (underlying X) n) :
    ∃ x, w.Matches x := by
  obtain ⟨y,hy⟩ := start w
  obtain ⟨z,hz,hpos⟩ := Moore.fill_cycle X h n
    ((show X _⦋n⦌ from w.face 0) - (X.δ 0).hom y) (by
      rintro m rfl j
      have e : (X.δ j).hom (w.face 0) = (X.δ 0).hom (w.face j.succ) :=
        (w.compat 0 j (Fin.zero_le j)).symm
      have t := (underlying X).δ_comp_δ_apply (Fin.zero_le j) y
      rw [Fin.castSucc_zero] at t
      change (X.δ 0).hom ((X.δ j.succ).hom y) = (X.δ j).hom ((X.δ 0).hom y) at t
      change (X.δ j).hom (_ - _) = _
      rw [map_sub,e,← t,hy,sub_self])
  refine ⟨z+y,fun j => ?_⟩
  change (X.δ j).hom (z+y) = _
  rw [map_add]
  cases j using Fin.cases with
  | zero => rw [hz,sub_add_cancel]
  | succ i => rw [hpos,zero_add,hy]

theorem connect (h : (N.obj X).Acyclic) (a b : underlying Y ⟶ underlying X) :
    ∃ H : underlying Y ⊗ Δ[1] ⟶ underlying X,
      endpoint _ 0 ≫ H = a ∧ endpoint _ 1 ≫ H = b := by
  let p := ChosenFiniteProducts.toUnit (underlying X)
  have hp : Covers p := by
    refine ⟨fun _ => ⟨(0 : X _⦋0⦌),Subsingleton.elim (α := PUnit.{u+1}) _ _⟩,?_⟩
    intro n w _ _
    obtain ⟨z,hz⟩ := shells h w
    exact ⟨z,hz,Subsingleton.elim (α := PUnit.{u+1}) _ _⟩
  let u : Fin 2 → (underlying Y ⟶ underlying X) := Fin.cases a fun _ => b
  obtain ⟨H,_,q⟩ := hp.cylinder (B := underlying Y) (ChosenFiniteProducts.toUnit _) u
    (fun _ => by apply NatTrans.ext; funext t x; exact Subsingleton.elim (α := PUnit.{u+1}) _ _)
  exact ⟨H,q 0,q 1⟩

end GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
