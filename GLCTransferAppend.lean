import GLCTransferComma
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
variable {k : Type u} [Field k] {X Y : Ch k} {p : X ⟶ X}
variable {n m : ℕ} {S K : SSet.{u}}

abbrev Word (n : ℕ) := ComposableArrows Shape n
theorem unique (a b : Shape) : a = b := by cases a; cases b; rfl

def entry (a : Word n) {i j : Idx (n+1)} (h : i ≤ j) : Bool :=
  if t : j.val < n+1 then
    a.map (homOfLE (show (⟨i.val,lt_of_le_of_lt h t⟩ : Idx n) ≤ ⟨j.val,t⟩ from h))
  else if i.val < n+1 then e else true

def append (a : Word n) : Word (n+1) where
  obj _ := Shape.star
  map f := entry a (leOfHom f)
  map_id i := by
    unfold entry
    split
    next t => exact a.map_id (⟨i.val,t⟩ : Idx n)
    next => rfl
  map_comp {i j l} f g := by
    have ij : i.val ≤ j.val := leOfHom f
    have jl : j.val ≤ l.val := leOfHom g
    by_cases v : l.val < n+1
    · have u := lt_of_le_of_lt jl v
      simp only [entry,dif_pos v,dif_pos u]
      exact a.map_comp (homOfLE (show (⟨i.val,lt_of_le_of_lt ij u⟩ : Idx n) ≤ ⟨j.val,u⟩ from ij))
        (homOfLE (show (⟨j.val,u⟩ : Idx n) ≤ ⟨l.val,v⟩ from jl))
    by_cases u : j.val < n+1
    · simp only [entry,dif_neg v,dif_pos u,if_pos u,if_pos (lt_of_le_of_lt ij u)]
      exact (common _).symm
    simp only [entry,dif_neg v,dif_neg u,if_neg u]
    exact (Bool.and_true _).symm

theorem entry_old (a : Word n) {i j : Idx n} (h : i ≤ j) :
    entry a (Fin.castSucc_le_castSucc_iff.mpr h) = a.map (homOfLE h) :=
  dif_pos j.isLt

theorem entry_cross (a : Word n) (i : Idx n) :
    entry a (Fin.castSucc_lt_last i).le = e := by
  simp [entry,i.isLt]

theorem words {a b : Word n}
    (h : ∀ (i j : Idx n) (l : i ≤ j),
      (show Bool from a.map (homOfLE l)) = b.map (homOfLE l)) : a = b := by
  refine CategoryTheory.Functor.ext (fun i => unique _ _) ?_
  intro i j f
  have t (x y : Shape) : (show Bool from eqToHom (unique x y)) = true := by
    cases x; cases y; rfl
  change (show Bool from a.map f) = ((show Bool from eqToHom (unique (a.obj i) (b.obj i))) &&
    ((show Bool from b.map f) && (show Bool from eqToHom (unique (b.obj j) (a.obj j)))))
  rw [t,Bool.and_true,Bool.true_and]
  exact h _ _ (leOfHom f)

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
