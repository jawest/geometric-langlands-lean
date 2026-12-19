import GLCChainRectFixed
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

namespace Signed
open DoubleRect.Sample
open PathRect.Control

/-- Retain the nondegenerate test tetrahedron on the first four
vertices and repeat the apex as many times as desired. -/
def pad (n : ℕ) : ⦋n+3⦌ ⟶ ⦋3⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨min i.val 3, by change min i.val 3 < 4;omega⟩,
    fun _ _ h => min_le_min_right 3 h⟩

def test (n : ℕ) (a : ℚ) : (LinearPost.nerve ℚ) _⦋n+3⦌ :=
  (LinearPost.nerve ℚ).map (pad n).op (liftedCell a)

theorem ear_pad (n : ℕ) : ear (n+2) ≫ pad n = SimplexCategory.δ (2 : Fin 4) := by
  ext i : 3
  fin_cases i
  · rfl
  · rfl
  apply Fin.ext
  change min (n+3) 3 = 3
  omega

theorem track (n : ℕ) (a : ℚ) :
    (LinearPost.nerve ℚ).map (ear (n+2)).op (test n a) = raw a := by
  unfold test
  rw [← FunctorToTypes.map_comp_apply,← op_comp,ear_pad]
  exact face a

theorem first_sign {a : ℚ} {D : ComposableArrows (Obj ℚ) (n+3)}
    (r : Run (n+2) 0 (strict D) (test n a)) :
    (LinearPost.nerve ℚ).map (lead (n+2)).op (strict D) = edge (changed a) := by
  rw [r.first_arrow (by omega),track]
  exact DoubleRect.named_arrow (raw a) f g (Control.fixed a).1 (Control.fixed a).2.1 (finish a)

theorem different {D E : ComposableArrows (Obj ℚ) (n+3)}
    (r : Run (n+2) 0 (strict D) (test n 1)) (s : Run (n+2) 0 (strict E) (test n (-1))) :
    D ≠ E := by
  rintro rfl
  exact Control.regression.1 (edge_injective ((first_sign r).symm.trans (first_sign s)))

end Signed

end GLCFoundations.ChainRect
