import GLCSpectralTelRegular
import GLCSpectralTelParts

/-! # The closed fiber as the desuspension of the signed cone -/

open CategoryTheory
open scoped Polynomial TensorProduct
open LaurentPolynomial
namespace GLCSpectral.Koszul.Telescope
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {i : ℤ}

open Finsupp

def desuspend (C : Data k V) : Data k V where
  gr j := C.gr (j-1)
  δ := -C.δ
  T := C.T
  up j x h := by
    rw [show j+1-1 = j-1+1 by omega]
    exact Submodule.neg_mem _ (C.up _ _ h)
  two j x h := by
    rw [show j+2-1 = j-1+2 by omega]
    exact C.two _ _ h
  sq x := by simp [C.sq]
  commute x := by simp [C.commute]

abbrev closed (C : Data k V) := desuspend (cone (start C))

theorem closed_grade (C : Data k V) (y x : Stages V) (b : V) :
    ((y,x),b) ∈ (closed C).gr i ↔
    (y ∈ pieces C (i-1) ∧ x ∈ pieces C i) ∧ b ∈ C.gr i := by
  change (y ∈ pieces C (i-1) ∧ x ∈ pieces C (i-1+1)) ∧ b ∈ C.gr (i-1+1) ↔ _
  rw [sub_add_cancel]

theorem closed_d (C : Data k V) (h : ∀ b, C.δ b = 0) (y x : Stages V) (b : V) :
    (closed C).δ ((y,x),b) = ((-(gap C x + single 0 b),0),0) := by
  have e (u : Stages V) : each C.δ u = 0 := Finsupp.ext (fun n => h (u n))
  change ( (-(each C.δ y + gap C x + single 0 b), -(-each C.δ x + 0)), -(-C.δ b)) = _
  rw [e,e,h,zero_add,neg_zero,add_zero,neg_zero,neg_neg]

variable (k : Type u) [Field k]

theorem regular_d (y x : Stages k[X]) (b : k[X]) :
    (closed (regular k)).δ ((y,x),b) = ((-(gap (regular k) x + single 0 b),0),0) :=
  closed_d _ (fun _ => rfl) _ _ _

def fiberMap : Morph (closed (regular k)) (desuspend (principal k)) where
  f := (residue k).comp ((stamp k).comp ((LinearMap.fst k _ _).comp (LinearMap.fst k _ _)))
  degree := by
    rintro j ⟨⟨y,x⟩,b⟩ hx
    exact ⟨stamp k y,stamp_degree k y ((closed_grade _ _ _ _).mp hx).1.1,rfl⟩
  chain := by
    rintro ⟨⟨y,x⟩,b⟩
    rw [regular_d]
    change residue k (stamp k (-(gap (regular k) x + single 0 b))) = -(0:Parts k)
    rw [map_neg,map_neg,map_add,stamp_gap,zero_add,stamp_zero]
    exact congrArg Neg.neg ((residue_zero k _).mpr ⟨b,rfl⟩)
  linear := by
    rintro ⟨⟨y,x⟩,b⟩
    change residue k (stamp k (each (regular k).T y)) = (Polynomial.X : k[X]) • residue k (stamp k y)
    rw [stamp_period,residue_shift]

theorem fiber_cycle (y x : Stages k[X]) (b : k[X])
    (h : (closed (regular k)).δ ((y,x),b) = 0) : x = 0 ∧ b = 0 := by
  rw [regular_d] at h
  have e : -(gap (regular k) x + single 0 b) = 0 := congrArg (fun p => p.1.1) h
  rw [neg_eq_zero] at e
  have h' := congrArg (stamp k) e
  rw [map_add,stamp_gap,zero_add,stamp_zero,map_zero,Polynomial.toLaurent_eq_zero] at h'
  rw [h',single_zero,add_zero] at e
  exact ⟨gap_injective _ (e.trans (map_zero _).symm),h'⟩

end
end GLCSpectral.Koszul.Telescope
