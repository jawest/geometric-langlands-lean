import GLCAffineCartierTransport

/-! A section on the actual zero-chart image with nonzero derivative. -/

open CategoryTheory Opposite AlgebraicGeometry ModuleCat Polynomial
open GLCAffineTildeHomUnique
open GLC1.ProjectiveLine.TwoChart (Side)
namespace GLCAffineCartier.Regular
open TwoChart Geometry
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
local notation "j₀" => GLC1.ProjectiveLine.TwoChart.chartMap k Side.zero

theorem chart_witness (P : Connections k p) (v : P.zero.affine.carrier)
    (hv : P.zero.affine.conn.op v ≠ 0) :
    ∃ s : Sec (sheaf (forgetPair P)) (j₀).opensRange,
      nabla P (j₀).opensRange s ≠ 0 := by
  let Q := forgetPair P
  let a := (zero_comparison Q).choose
  let b := (infinity_comparison Q).choose
  let M := Q.zero.affine
  let U := (j₀).opensRange
  let V := j₀ ⁻¹ᵁ U
  have nz : numerator M V (P.zero.affine.conn.op v) ≠ 0 := by
    have hV : V = ⊤ := Scheme.Hom.preimage_opensRange _
    rw [hV]
    have hz : numerator M ⊤ 0 = 0 := (ModuleCat.Tilde.toOpen M ⊤).hom.map_zero
    exact fun h => hv (numerator_injective M (h.trans hz.symm))
  obtain ⟨s, hs⟩ := (left_bijective (intersection k) a b U le_rfl).2
    (numerator M V v)
  refine ⟨s, fun h => nz ?_⟩
  have e := (nabla_zero P U s).symm
  rw [h, hs] at e
  exact (action_numerator M (affine P.zero.affine) V v).symm.trans
    (e.trans (map_zero ((left (intersection k) (a ≪≫ formChange P) b).val.app (op U)).hom))

/-- The Cartier image of the simple-pole line has a horizontal local
generator u. Differentiating X • u gives u, even though the p-th
iterate on the same chart vanishes. -/
theorem pole_test (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p] :
    let P := (matchingEquivalence k p).functor.obj (poleLine k)
    ∃ s : Sec (sheaf (forgetPair P)) (GLC1.ProjectiveLine.TwoChart.chartMap k Side.zero).opensRange,
      nabla P (GLC1.ProjectiveLine.TwoChart.chartMap k Side.zero).opensRange s ≠ 0 := by
  intro P
  let M := ModuleCat.of k[X] k[X]
  let e := (equivalence k p).unit.app M
  let u : invariant P.zero.affine := e (1 : k[X])
  have hu : u.val ≠ 0 := by
    intro h
    have e0 : e (1 : k[X]) = e 0 := by
      rw [map_zero]
      exact Subtype.ext h
    exact (one_ne_zero : (1 : k[X]) ≠ 0) ((ConcreteCategory.bijective_of_isIso e).1 e0 : (1 : k[X]) = 0)
  apply chart_witness P ((X : k[X]) • u.val)
  have hz : P.zero.affine.conn.op u.val = 0 := u.property
  rwa [P.zero.affine.conn.leibniz, derivative'_apply, derivative_X, one_smul, hz, smul_zero, add_zero]

end
end GLCAffineCartier.Regular
