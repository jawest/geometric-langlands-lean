import GLCSpectralHomQuasiIso

/-! # The free module maps to k[1] by the first epsilon coefficient -/

open CategoryTheory DualNumber
namespace GLCSpectral.Koszul
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {M N : DG k} {i : ℤ}

variable (k : Type u) [Field k]

def minusOne : Data k k where
  gr j := if j = -1 then ⊤ else ⊥
  δ := 0
  T := 0
  up _ _ _ := Submodule.zero_mem _
  two _ _ _ := Submodule.zero_mem _
  sq _ := rfl
  commute _ := rfl

theorem minus_degree (a : k) : a ∈ (minusOne k).gr i ↔ (i ≠ -1 → a = 0) := by
  by_cases h : i = -1 <;> simp [minusOne,h]

theorem free_zero (x : Seq (regular k)) : boundary (regular k) x 0 = 0 :=
  boundary_zero x

theorem free_succ (x : Seq (regular k)) (n : ℕ) :
    boundary (regular k) x (n+1) = -(ε * x n) := zero_sub _

def residue : Morph (hom (regular k)) (minusOne k) where
  f := { toFun := fun x => (x 0).snd
         map_add' _ _ := rfl
         map_smul' _ _ := rfl }
  degree j x hx := (minus_degree k _).mpr fun h => (row_iff.mp hx 0).2 (by omega)
  chain x := by
    change (boundary (regular k) x 0).snd = 0
    rw [free_zero]; rfl
  linear _ := rfl

theorem residue_T (x : Seq (regular k)) :
    (residue k).f (action (hom (regular k)) Polynomial.X x) = 0 := by
  rw [polynomial_linear, action_X]; rfl

def topCell (a : k) : Seq (regular k) := fun | 0 => a • (ε : k[ε]) | _+1 => 0

theorem top_degree (a : k) (ha : a ∈ (minusOne k).gr i) :
    topCell k a ∈ rows (regular k) i := by
  apply row_iff.mpr
  rintro (_|n)
  · by_cases h : i = -1
    · subst i
      rw [show -2*((0:ℕ):ℤ)+ -1 = -1 by decide]
      exact Submodule.smul_mem _ _ (generators k).2.1
    · rw [(minus_degree _ _).mp ha h]
      simp only [topCell,zero_smul]; exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

theorem top_closed (a : k) : boundary (regular k) (topCell k a) = 0 := by
  funext n
  cases n with
  | zero => exact free_zero _ _
  | succ n =>
    rw [free_succ]
    cases n <;> simp [topCell, mul_smul_comm]

def undo (x : Seq (regular k)) : Seq (regular k) := fun n => -epsStrip k (x (n+1))

theorem undo_degree {x : Seq (regular k)} (hx : x ∈ rows (regular k) i) :
    undo k x ∈ rows (regular k) (i-1) := by
  apply row_iff.mpr
  intro n
  rw [show -2*(n:ℤ)+(i-1) = -2*((n+1:ℕ):ℤ)+i+1 by omega]
  exact Submodule.neg_mem _ (epsStrip_degree k _ _ (row_iff.mp hx (n+1)))

theorem undo_cycle {x : Seq (regular k)} (hc : boundary (regular k) x = 0)
    (hr : (residue k).f x = 0) : boundary (regular k) (undo k x) = x := by
  have h (n : ℕ) : ε * x n = 0 := neg_eq_zero.mp ((free_succ k x n).symm.trans (congrFun hc _))
  funext n
  cases n with
  | zero =>
    have e := epsStrip_law k (x 0)
    change (x 0).snd = 0 at hr
    rw [h, map_zero, add_zero] at e
    rw [free_zero, ← e]
    simp [epsStrip, hr]
  | succ n =>
    have e := epsStrip_law k (x (n+1))
    rw [h, map_zero, add_zero] at e
    rw [free_succ, undo, mul_neg, neg_neg, e]

theorem residue_qis : QuasiIso (induced (residue k)) := by
  apply strict_qis
  · intro j a ha _
    exact ⟨_,top_degree k a ha,top_closed k a,0,Submodule.zero_mem _,by
      change (0:k) + (a • (ε : k[ε])).snd = a
      simp⟩
  · rintro j x hx hc ⟨_,_,e⟩
    exact ⟨_,undo_degree k hx, undo_cycle k hc e.symm⟩

end
end GLCSpectral.Koszul
