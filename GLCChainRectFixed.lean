import GLCChainRectRun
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

local notation "N" => LinearPost.nerve k
variable {m l : ℕ} {U T : (LinearPost.nerve k) _⦋n+1⦌}

theorem Move.preserves {h : m < n} (d : Move h U T) (f : ⦋l⦌ ⟶ ⦋n+1⦌)
    (skip : ∀ i, (f.toOrderHom i).val ≠ m+1) :
    (N).map f.op U = (N).map f.op T := by
  obtain ⟨H,b,t,a,_⟩ := d
  have e := constant_ends H f (a f skip)
  rw [b,t,pull_simplex,pull_simplex] at e
  exact SSet.yonedaEquiv.symm.injective e

/-- Every operator whose values are in the straightened prefix
or the tip has exactly the same value at both ends of the run. -/
theorem Run.preserves (r : Run n m U T) (f : ⦋l⦌ ⟶ ⦋n+1⦌)
    (skip : ∀ i, (f.toOrderHom i).val ≤ m ∨ (f.toOrderHom i).val = n+1) :
    (N).map f.op U = (N).map f.op T := by
  induction r with
  | stop => rfl
  | next h p _ ih =>
    exact (ih (fun i => (skip i).imp_left Nat.le.step)).trans
      (p.preserves f (fun i => by have := skip i; omega))

theorem Run.long (r : Run n m U T) :
    (N).map (span n).op U = (N).map (span n).op T := by
  apply r.preserves
  intro i
  fin_cases i
  · exact .inl (Nat.zero_le _)
  exact .inr rfl

theorem Run.first_arrow (r : Run n 0 U T) (h : 0 < n) :
    (N).map (lead n).op U = edge (first ((N).map (ear n).op T)) := by
  cases r with
  | stop => omega
  | next _ p q =>
    obtain ⟨_,_,_,_,mark,_⟩ := p
    exact (q.preserves (lead n) (fun i => .inl (show i.val ≤ 1 from Fin.le_last i))).trans (mark rfl)

end GLCFoundations.ChainRect
