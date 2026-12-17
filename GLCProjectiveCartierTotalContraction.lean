import GLCProjectiveCartierTotalComplex
import GLCProjectiveCartierTotalInverse

/-! Explicit total homotopy. Vertical inversion has opposite signs in Čech degrees zero and one. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
namespace GLC1.ProjectiveLine.Cartier.Pushed
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart
variable (k : Type u) [Field k]
local notation "Z" => model k

namespace Retraction
variable {k} {A B M N : (model k).Modules} {d : M ⟶ N} (t : Retraction A B d)

def h₁ : Mid k M N →ₗ[k] C₀ k M := (faces t.h).comp (LinearMap.snd _ _ _)
def h₂ : C₁ k N →ₗ[k] Mid k M N := (-edge t.h).prod 0

theorem contract₀ (x : C₀ k M) :
    t.h₁ (d₀ d x) + faces t.i (faces t.r x) = x :=
  congrArg (fun l => faces l x) t.dh

theorem contract₁ (x : Mid k M N) :
    d₀ d (t.h₁ x) + t.h₂ (d₁ d x) +
      middle t.i t.j (middle t.r t.s x) = x := by
  apply Prod.ext
  · change δ M (faces t.h x.2) + -edge t.h (δ N x.2 - edge d x.1) +
      edge t.i (edge t.r x.1) = x.1
    rw [square, map_sub, neg_sub, add_sub_cancel, edge_comp, edge_comp]
    exact congrArg (fun l => edge l x.1) t.dh
  · change faces d (faces t.h x.2) + 0 + faces t.j (faces t.s x.2) = x.2
    rw [add_zero]
    exact congrArg (fun l => faces l x.2) t.hd

theorem contract₂ (x : C₁ k N) :
    d₁ d (t.h₂ x) + edge t.j (edge t.s x) = x := by
  change δ N 0 - edge d (-edge t.h x) + edge t.j (edge t.s x) = x
  rw [map_zero, map_neg, sub_neg_eq_add, zero_add]
  exact congrArg (fun l => edge l x) t.hd

theorem square_zero (x : C₁ k N) : t.h₁ (t.h₂ x) = 0 := map_zero (faces t.h)

end Retraction

open FormSum
attribute [local instance] FormSum.exists_biproduct PowerSum.exists_biproduct
variable (p : ℕ) [NeZero p] [CharP k p]

/-- The ordinary direct image, using the signed differential on all opens. -/
def pushedTotal := total (Global.pushD k p)

/-- The remaining vertical map is zero from twist 0 to twist −2. -/
def contraction : Retraction (Equalizer.sheaf k 0) (Equalizer.sheaf k (-2))
    (Global.pushD k p) :=
  diagonal (Global.pushD k p) (source k p) (splitting k p) (entry k p) (back k p)
    (differential_matrix k p) (dif_pos rfl) (dif_pos rfl) (entry_back k p) (back_entry k p)

end
end GLC1.ProjectiveLine.Cartier.Pushed
