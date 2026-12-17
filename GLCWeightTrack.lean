import GLCWeightCanonical

/-! # A concrete nested path for detecting the whole diagonal track -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q : ℕ}

def staircase (n : ℕ) : (Right.leg (first.{u} n)) _⦋n⦌ where
  obj r := {
    I := {p | p = endPt n ∨ ∃ y : V.{u} n, y.down ≤ r ∧ old y = p}
    left := .inr ⟨_,Fin.zero_le _,rfl⟩
    right := .inl rfl
    left_le := fun x _ => show 0 ≤ (show V.{u} (n+1) from x).down from Fin.zero_le _
    le_right := fun _ _ => le_end _ }
  map f := ⟨⟨by
    rintro _ (h|⟨y,h,e⟩)
    · exact .inl h
    exact .inr ⟨y,h.trans (leOfHom f),e⟩⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem cut_staircase (n : ℕ) : cut (staircase.{u} n) = 𝟙 _ := by
  ext r : 3
  refine le_antisymm ?_ (le_cut (staircase.{u} n) (ULift.up r) (x := ULift.up r)
    (Or.inr ⟨ULift.up r,le_rfl,rfl⟩))
  obtain h|⟨y,h,e⟩ := cut_mem (staircase.{u} n) (ULift.up r)
  · exact (old_ne _ h).elim
  exact (Fin.castSucc_injective _ (congrArg ULift.down e)).symm.le.trans h

def trace (c : (fiber T X) _⦋n⦌) (j : vectors X) (a : (BK.flag X j) _⦋n⦌) :=
  ((diagonalFamily T X c j a).maps (first n)).app (op ⦋n⦌) (staircase n)

theorem trace_fromEnd (z : (BK.total T X) _⦋n⦌) (j : vectors X) (a : (BK.flag X j) _⦋n⦌) :
    ((orient (piece T X j)).app (op ⦋n⦌)).hom (trace T X (fromEnd T X z) j a) =
      sample T X z j a := by
  rw [trace,diagonal_fromEnd]
  change ((orient (piece T X j)).app (op ⦋n⦌)).hom ((BK.coord T X j).map (cut (staircase n)).op
    (((undo (piece T X j)).app (op ⦋n⦌)).hom (sample T X z j a))) = _
  rw [cut_staircase,op_id,FunctorToTypes.map_id_apply]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (NatTrans.congr_app (involution (piece T X j)) (op ⦋n⦌))) _

theorem orient_degenerate (A : SimplicialObject (ModuleCat.{u} k)) (x : A _⦋0⦌) :
    ((orient A).app (op ⦋1⦌)).hom ((A.σ 0).hom x) = (A.σ 0).hom x := by
  have e := FunctorToTypes.naturality _ _ (underlyingMap (orient A)) (SimplexCategory.σ 0).op x
  change ((orient A).app (op ⦋1⦌)).hom ((A.map (Span.turn (SimplexCategory.σ 0)).op).hom x) =
    (A.σ 0).hom (((orient A).app (op ⦋0⦌)).hom x) at e
  rw [show Span.turn (SimplexCategory.σ (0 : Fin 1)) = SimplexCategory.σ 0 from
    by ext r : 3; fin_cases r <;> rfl,orient_zero] at e
  exact e

end GLCFoundations.FieldStages.Weights
