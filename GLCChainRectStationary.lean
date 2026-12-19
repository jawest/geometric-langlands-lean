import GLCChainRectSweep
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

variable {m l : ℕ}

def includeSide (f : ⦋l⦌ ⟶ ⦋n+1⦌) : (Δ[l] ⊗ Δ[1] : SSet.{u}) ⟶ Box n where
  app t x := ((SSet.stdSimplex.map f).app t x.1,x.2)
  naturality _ _ _ := rfl

def forget (l : ℕ) : (Δ[l] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[l] where
  app _ x := x.1
  naturality _ _ _ := rfl

def Stationary (H : Box.{u} n ⟶ S) (f : ⦋l⦌ ⟶ ⦋n+1⦌) : Prop :=
  includeSide f ≫ H = forget l ≫ SSet.stdSimplex.map f ≫ atTime n 1 ≫ H

/-- Every face avoiding the moving vertex is constant for the whole
parameter interval. In particular the old strict prefix stays fixed. -/
theorem stationary (L : Family S) (h : L.dom (panel n m)) (f : ⦋l⦌ ⟶ ⦋n+1⦌)
    (skip : ∀ i, (f.toOrderHom i).val ≠ m+1) : Stationary (prism L h) f := by
  apply NatTrans.ext
  funext t x
  let y := (includeSide f).app t x
  let z := (atTime n 1).app t ((SSet.stdSimplex.map f).app t x.1)
  have e : sweep m y = sweep m z := by
    apply ULift.ext
    refine ComposableArrows.ext (fun i => ?_) (fun _ _ => Subsingleton.elim _ _)
    change slide m (f.toOrderHom (x.1.down.toOrderHom i)).val (x.2.down.toOrderHom i) =
      slide m (f.toOrderHom (x.1.down.toOrderHom i)).val 1
    have a := skip (x.1.down.toOrderHom i)
    unfold slide label
    split_ifs <;> omega
  exact L.val_eq _ _ e

def span (n : ℕ) : ⦋1⦌ ⟶ ⦋n+1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if i = 0 then 0 else Fin.last _, by
    intro i j e
    dsimp only
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact (absurd e (by decide)) | exact (show (0 : Fin (n+2)) ≤ Fin.last _ from Fin.zero_le _ )⟩

theorem skips (h : m < n) : ∀ i, ((span n).toOrderHom i).val ≠ m+1 := by
  intro i
  fin_cases i
  · exact Nat.zero_ne_add_one m
  exact (show n+1 ≠ m+1 by omega)

theorem constant_ends (H : Box.{u} n ⟶ S) (f : ⦋l⦌ ⟶ ⦋n+1⦌) (e : Stationary H f) :
    SSet.stdSimplex.map f ≫ atTime n 0 ≫ H = SSet.stdSimplex.map f ≫ atTime n 1 ≫ H := by
  let u : Δ[l] ⟶ (Δ[l] ⊗ Δ[1] : SSet.{u}) := {
    app := fun t x => (x,SSet.stdSimplex.const 1 0 t)
    naturality := fun _ _ _ => rfl }
  exact congrArg (fun a => u ≫ a) e

end GLCFoundations.ChainRect
