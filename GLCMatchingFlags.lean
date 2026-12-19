import GLCMatchingMapped
import GLCOverlapTest
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Matching
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (reverse clock)
open CoherentNerve.Right (arr extend)
open FiniteSubcomplex.Envelope
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Windows (Bounds part)
local notation "𝕀" => EndpointPath.I
variable {X Y S K L P : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

namespace Rational
open Wide.Rational (Index Big flag)
open Capped (Closed NoWeakTop)

theorem noTop : NoWeakTop Big :=
  fun x => ⟨(x.1,x.2.1+1,x.2.2),⟨fun f => (Nat.not_succ_le_self _) (leOfHom f.2.1)⟩⟩

def seed (i : Fin 2) : Big := (∅,i.val,i.val)
def request (i : Fin 2) : Bounds Big := ({seed i},{label (𝟙 (seed i))})

theorem seed_mem (i : Fin 2) : vertex (seed i) ∈ (part (request i)).obj _ :=
  ⟨fun _ => Finset.mem_singleton_self _, fun _ _ _ => Finset.mem_singleton_self _⟩

def Three (z : (shape Big) _⦋2⦌) :=
  z.down.obj 0 ≠ z.down.obj 1 ∧ z.down.obj 0 ≠ z.down.obj 2 ∧ z.down.obj 1 ≠ z.down.obj 2

theorem flags : Three (flag 1 0) ∧ Three (flag 0 1) := by
  have h {a b : Big} (e : a.2 ≠ b.2) : a ≠ b := fun t => e (congrArg Prod.snd t)
  constructor <;> refine ⟨h ?_,h ?_,h ?_⟩ <;> decide

/-- Neither two-vertex prescription already contains either triangle. -/
theorem missing {w : Bounds Big} (c : Closed w) (i : Fin 2)
    {z : (shape Big) _⦋2⦌} (h : Three z) :
    z ∉ (piece c (request i).1).obj _ := by
  intro l
  have m (j : Fin 3) : z.down.obj j = c.tip ∨ z.down.obj j = seed i := by
    simpa only [request,Finset.mem_insert,Finset.mem_singleton] using
      (l.1 j)
  rcases m 0 with a|a <;> rcases m 1 with b|b <;> rcases m 2 with d|d <;>
    first | exact h.1 (a.trans b.symm) | exact h.2.1 (a.trans d.symm) | exact h.2.2 (b.trans d.symm)

end Rational

end GLCFoundations.FilteredField.Matching
