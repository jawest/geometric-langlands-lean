import GLCTelCenter
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
open Sums
open PathExtension EndpointPath
open scoped ZeroObject
variable {F : ℕ → Ch k} {f : ∀ j, F j ⟶ F (j+1)}
open CochainComplex HomologicalComplex

/-- Consecutive arrows, glued at their common vertices. A constant
simplex is always written at the start of the following edge. -/
@[ext] structure Segment (n : ℕ) : Type u where
  j : ℕ
  flag : ⦋n⦌ ⟶ ⦋1⦌
  first : flag.toOrderHom 0 = 0

namespace Segment
def place (j : ℕ) (θ : ⦋n⦌ ⟶ ⦋1⦌) : Segment.{u} n :=
  if e : θ.toOrderHom 0 = 0 then ⟨j,θ,e⟩ else
    ⟨j+1,down n ≫ SimplexCategory.δ 1,rfl⟩

def atIndex (b : Segment n) (i : Fin (n+1)) := b.j + (b.flag.toOrderHom i).val

theorem one (θ : ⦋n⦌ ⟶ ⦋1⦌) (h : θ.toOrderHom 0 ≠ 0) :
    θ = down n ≫ SimplexCategory.δ 0 := by
  ext i : 3
  change θ.toOrderHom i = (1 : Fin 2)
  have e : θ.toOrderHom 0 ≤ θ.toOrderHom i := θ.toOrderHom.monotone (Fin.zero_le _)
  change (θ.toOrderHom 0 : Fin 2) ≠ 0 at h
  have hh : ∀ x y : Fin 2, x ≤ y → x ≠ 0 → y = 1 := by decide
  exact hh _ _ e h

theorem place_val (j : ℕ) (θ : ⦋n⦌ ⟶ ⦋1⦌) (i : Fin (n+1)) :
    (place.{u} j θ).atIndex i = j + (θ.toOrderHom i).val := by
  unfold place
  split
  · rfl
  next e => rw [one θ e];rfl

theorem determine {b c : Segment.{u} n} (h : ∀ i, b.atIndex i = c.atIndex i) : b = c := by
  have e : b.j = c.j := by simpa only [atIndex,b.first,c.first,Fin.val_zero,Nat.add_zero] using h 0
  apply Segment.ext e
  ext i : 3
  have z := h i
  rw [atIndex,atIndex,e] at z
  exact Fin.ext (Nat.add_left_cancel z)

def cut (θ : ⦋m⦌ ⟶ ⦋n⦌) (b : Segment.{u} n) : Segment.{u} m := place b.j (θ ≫ b.flag)
theorem at_cut (θ : ⦋m⦌ ⟶ ⦋n⦌) (b : Segment.{u} n) (i : Fin (m+1)) :
    (cut θ b).atIndex i = b.atIndex (θ.toOrderHom i) := place_val _ _ _
end Segment

def spine : SSet.{u} where
  obj t := Segment.{u} t.unop.len
  map θ := Segment.cut (arr θ.unop)
  map_id _ := by funext b; apply Segment.determine; intro i; exact Segment.at_cut _ b i
  map_comp θ ψ := by
    funext b
    apply Segment.determine
    intro i
    exact (Segment.at_cut _ b i).trans ((Segment.at_cut (arr ψ.unop) (Segment.cut (arr θ.unop) b) i).trans (Segment.at_cut (arr θ.unop) b _)).symm

def generator (j : ℕ) : spine.{u} _⦋1⦌ := ⟨j,𝟙 _,rfl⟩

theorem meeting (j : ℕ) : spine.{u}.δ 0 (generator j) = spine.δ 1 (generator (j+1)) := by
  apply Segment.determine
  intro i
  fin_cases i
  rfl

end GLCFoundations.FieldStages.Weights.Telescope
