import GLCJetSymScalar
import GLCJetSymAction
import GLCJetCatControl

/-! The two hexagons send an ordered triple around opposite cycles.
One ordered linear functional on the rational plane separates them. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue CategoryTheory
namespace GLCJet.Tower.Sym
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 430000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 160
set_option synthInstance.maxHeartbeats 220000
open Cat Ten

open CategoryTheory.MonoidalCategory SecondDiagonal.Test
local notation "V" => (Fin 2 → P)
local notation "X₀" => Cat.start

def x : V := ![1,0]
def y : V := ![0,1]
def z : V := ![-3,2]

def probe : V ⊗[P] (V ⊗[P] V) →ₗ[P] P :=
  let mul := TensorProduct.lift (LinearMap.mul P P)
  let π : Fin 2 → V →ₗ[P] P := fun i => LinearMap.proj i
  let inner := mul.comp (TensorProduct.map (π 0) (π 0 + π 1))
  mul.comp (TensorProduct.map (π 1) inner)

theorem probe_pure (u v w : V) :
    probe (u ⊗ₜ[P] (v ⊗ₜ[P] w)) = u 1 * (v 0 * (w 0 + w 1)) := rfl

def clockwise : (X₀ ⊗ X₀) ⊗ X₀ ⟶ X₀ ⊗ (X₀ ⊗ X₀) :=
  ((β_ X₀ X₀).hom ▷ X₀) ≫ (α_ X₀ X₀ X₀).hom ≫ (X₀ ◁ (β_ X₀ X₀).hom)

def anticlockwise : X₀ ⊗ (X₀ ⊗ X₀) ⟶ (X₀ ⊗ X₀) ⊗ X₀ :=
  (X₀ ◁ (β_ X₀ X₀).hom) ≫ (α_ X₀ X₀ X₀).inv ≫ ((β_ X₀ X₀).hom ▷ X₀)

def plusCycle : P := probe (clockwise.1 ((x ⊗ₜ[P] y) ⊗ₜ[P] z))

def minusCycle : P :=
  probe ((α_ X₀ X₀ X₀).hom.1 (anticlockwise.1 (x ⊗ₜ[P] (y ⊗ₜ[P] z))))

theorem signed_hexagons : plusCycle = -3 ∧ minusCycle = 2 := by
  have a : clockwise = forward X₀ X₀ X₀ := (forward_eq X₀ X₀ X₀).symm
  have b : anticlockwise = reverse X₀ X₀ X₀ := (reverse_eq X₀ X₀ X₀).symm
  constructor
  · rw [plusCycle,a]
    refine (congrArg probe (forward_apply X₀ X₀ X₀ x y z)).trans ?_
    change probe (y ⊗ₜ[P] (z ⊗ₜ[P] x)) = _
    rw [probe_pure]
    simp [x,y,z]
  · rw [minusCycle,b]
    have e := congrArg (α_ X₀ X₀ X₀).hom.1 (reverse_apply X₀ X₀ X₀ x y z)
    refine (congrArg probe (e.trans (alpha_apply X₀ X₀ X₀ z x y))).trans ?_
    change probe (z ⊗ₜ[P] (x ⊗ₜ[P] y)) = _
    rw [probe_pure]
    simp [x,y,z]

theorem rational_control :
    MvPolynomial.aeval ![(0:ℚ),1] plusCycle = -3 ∧
    MvPolynomial.aeval ![(0:ℚ),1] minusCycle = 2 ∧
    plusCycle ≠ 0 ∧ minusCycle ≠ 0 ∧ plusCycle ≠ minusCycle := by
  rw [signed_hexagons.1,signed_hexagons.2]
  norm_num

end
end GLCJet.Tower.Sym
