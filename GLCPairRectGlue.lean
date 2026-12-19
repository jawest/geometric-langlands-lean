import GLCPairRectShape
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PairRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

theorem tag_cross (b : Bool) (i j : Fin 2) (f : i ⟶ j) (h : i ≠ j) :
    label ((ComposableArrows.mk₁ (branch b)).map f) = b := by
  have l := leOfHom f
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | (cases b <;> rfl) | exact (by contradiction)

theorem overlap (b : Bool) (x : (Δ[1] : SSet.{u}).obj t) :
    tag ((leg b).app t x) = b ∨ ∃ i, x = stdSimplex.const 1 i t := by
  let a := x.down.toOrderHom
  by_cases e : a 0 = a (Fin.last _)
  · right
    refine ⟨a 0,?_⟩
    apply stdSimplex.objEquiv.injective
    ext i : 3
    exact le_antisymm ((a.monotone (Fin.le_last i)).trans e.ge) (a.monotone (Fin.zero_le i))
  exact Or.inl (tag_cross b _ _ (homOfLE (a.monotone (Fin.zero_le _))) e)

variable {P : SSet.{u}} (F : Bool → (Δ[1] ⊗ P ⟶ S))
    (h : ∀ b c i t (y : P.obj t), (F b).app t (stdSimplex.const 1 i t,y) =
      (F c).app t (stdSimplex.const 1 i t,y))

include h in
theorem paste_eval (b : Bool) (x : (Δ[1] : SSet.{u}).obj t) (y : P.obj t) :
    (F (tag ((leg b).app t x))).app t (word ((leg b).app t x),y) = (F b).app t (x,y) := by
  rw [read_word]
  rcases overlap b x with e|⟨i,rfl⟩
  · rw [e]
  exact h _ _ _ _ _

/-- Gluing with arbitrary simplicial parameters. -/
def paste (agree : ∀ b c i t (y : P.obj t), (F b).app t (stdSimplex.const 1 i t,y) =
    (F c).app t (stdSimplex.const 1 i t,y)) : K ⊗ P ⟶ S where
  app t z := (F (tag z.1)).app t (word z.1,z.2)
  naturality := by
    intro s t f
    funext z
    obtain ⟨x,y⟩ := z
    obtain ⟨b,w,rfl⟩ : ∃ b w, (leg b).app s w = x := ⟨_,_,cover x⟩
    change (F (tag (K.map f ((leg b).app s w)))).app t
      (word (K.map f ((leg b).app s w)),P.map f y) =
      S.map f ((F (tag ((leg b).app s w))).app s (word ((leg b).app s w),y))
    rw [show K.map f ((leg b).app s w) = (leg b).app t ((Δ[1] : SSet.{u}).map f w) from
      (congrFun ((leg b).naturality f) w).symm, paste_eval F agree, paste_eval F agree]
    exact congrFun ((F b).naturality f) (w,y)

end GLCFoundations.PairRect
