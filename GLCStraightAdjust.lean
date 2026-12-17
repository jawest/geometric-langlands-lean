import GLCStraightFrame
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Straight
open CoherentNerve.Span (clock)
open EndpointPath (I run transpose run_pre run_transpose run_eval run_injective)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
variable {Z : ℕ → SSet.{u}} {r : ∀ i, Z (i+1) ⟶ Z i}
variable {D E : ℕ ⥤ SSet.{u}} {c : Cocone D}

def turn (X : SSet.{u}) (i : Fin 2) := endpoint X i ▷ I

theorem adjust [SSet.KanComplex Y] (H B : (P ⊗ I) ⊗ I ⟶ Y)
    (start : endpoint _ 0 ≫ B = endpoint _ 1 ≫ H)
    (fix : ∀ i, turn P i ≫ B = fst P ≫ endpoint P i ≫ endpoint _ 1 ≫ H) :
    ∃ G : (P ⊗ I) ⊗ I ⟶ Y, (∀ i, turn P i ≫ G = turn P i ≫ H) ∧
      endpoint _ 0 ≫ G = endpoint _ 0 ≫ H ∧ endpoint _ 1 ≫ G = endpoint _ 1 ≫ B := by
  let a (i) := fst _ ≫ turn P i ≫ H
  let b : Fin 2 → ((P ⊗ I) ⊗ I ⟶ Y) :=
    Fin.cases (fst _ ≫ endpoint _ 0 ≫ H) (fun _ => B)
  have e (i j) : turn P j ≫ a i = turn P i ≫ b j := by
    fin_cases j
    · rfl
    exact (fix i).symm
  obtain ⟨w,l,r⟩ := paste (fun i => transpose (a i)) (fun j => transpose (b j)) (by
    intro i j
    apply run_injective
    rw [run_pre,run_pre,run_transpose,run_transpose]
    exact e i j)
  have low (i) : row P i ▷ I ≫ run w = a i := by
    rw [← run_pre,l,run_transpose]
  have high (i) : col P i ▷ I ≫ run w = b i := by
    rw [← run_pre,r,run_transpose]
  have init : endpoint _ 0 ≫ run w = (frame P).ι ≫ H := by
    apply frame_ext
    · intro i
      exact congrArg (fun z => endpoint _ 0 ≫ z) (low i)
    intro i
    fin_cases i
    · exact congrArg (fun z => endpoint _ 0 ≫ z) (high 0)
    exact (congrArg (fun z => endpoint _ 0 ≫ z) (high 1)).trans start
  obtain ⟨W,_,hw⟩ := forward (frame P) H (run w)
    (fun t x => congrFun (NatTrans.congr_app init t) x)
  have hh : (frame P).ι ≫ endpoint _ 1 ≫ W = endpoint _ 1 ≫ run w :=
    NatTrans.ext (funext fun t => funext fun x => hw t x (clock t 1))
  refine ⟨endpoint _ 1 ≫ W,fun i => ?_,?_,?_⟩
  · exact (congrArg (fun z => row P i ≫ z) hh).trans
      (congrArg (fun z => endpoint _ 1 ≫ z) (low i))
  · exact (congrArg (fun z => col P 0 ≫ z) hh).trans
      (congrArg (fun z => endpoint _ 1 ≫ z) (high 0))
  exact (congrArg (fun z => col P 1 ≫ z) hh).trans
    (congrArg (fun z => endpoint _ 1 ≫ z) (high 1))

end GLCFoundations.Spaces.Straight
